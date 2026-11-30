/* NEON BLOCKS - SDL3 edition
 * Single-file falling-block puzzle for Cxxdroid with SDL3.
 * Compile/link with the SDL3 library provided by your Cxxdroid setup.
 */
#include <SDL3/SDL.h>
#include <stdbool.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <time.h>

#define BW 10
#define BH 20
#define QN 5

typedef struct { int type, rot, x, y; } Piece;
static const uint16_t shapes[7][4] = {
    {0x0F00,0x2222,0x00F0,0x4444}, /* I */
    {0x6600,0x6600,0x6600,0x6600}, /* O */
    {0x0E40,0x4C40,0x4E00,0x4640}, /* T */
    {0x06C0,0x8C40,0x6C00,0x4620}, /* S */
    {0x0C60,0x4C80,0xC600,0x2640}, /* Z */
    {0x08E0,0x6440,0x0E20,0x44C0}, /* J */
    {0x02E0,0x4460,0x0E80,0xC440}  /* L */
};
static const SDL_Color colors[8] = {
    {0,0,0,255},{40,225,255,255},{255,210,65,255},{190,90,255,255},
    {70,245,150,255},{255,80,120,255},{75,125,255,255},{255,155,55,255}
};
static int board[BH][BW], bag[7], bagPos=7, queue[QN];
static Piece cur;
static int held=-1, holdUsed=0;
static int score=0, lines=0, level=1, combo=-1;
static int bestScore=0, gameMode=0;
static Uint64 gameStart=0;
static Uint64 pauseStarted=0;
static Uint64 moveRepeatAt=0;
static Uint64 repeatStartAt=0;
static Uint64 keyRepeatAt=0;
static int repeatAction=-1;
static bool keyLeftHeld=false, keyRightHeld=false;
static bool trackedFingerActive=false, trackedMouseActive=false;
static SDL_FingerID trackedFingerId=0;
#define DAS_DELAY 170
#define ARR_INTERVAL 45
#define MAX_LOCK_RESETS 15
static int lockResets=0;
static int finalTime=120;
static const char *mode_names[] = {"MARATHON", "SPRINT 40", "ULTRA 120", "ZEN"};
static const char *SAVE_FILE = "neon_blocks_save.dat";
static bool softDropHeld=false;
static Uint64 lockStart=0;
#define LOCK_DELAY 450
static bool running=true, gameOver=false, paused=false, started=false, victory=false;
static char statusMessage[48] = "";
static Uint64 statusUntil=0;
static Uint64 lastFall=0;
static Uint64 fallMs=700;
static SDL_Window *win=NULL;
static SDL_Renderer *ren=NULL;
static int sw=480, sh=800;
static int cellSize=24;
static SDL_FRect boardRect;

enum { ACT_LEFT, ACT_RIGHT, ACT_ROTATE, ACT_DOWN, ACT_DROP, ACT_HOLD, ACT_PAUSE, ACT_PLAY, ACT_CCW };

typedef struct { SDL_FRect r; const char *label; int action; } Button;
static Button buttons[9];
static bool sidePanelsVisible=true;

static void color(Uint8 r,Uint8 g,Uint8 b,Uint8 a){ SDL_SetRenderDrawColor(ren,r,g,b,a); }
static void fill(float x,float y,float w,float h,SDL_Color c){ SDL_FRect r={x,y,w,h}; SDL_SetRenderDrawColor(ren,c.r,c.g,c.b,c.a); SDL_RenderFillRect(ren,&r); }
static void outline(float x,float y,float w,float h,SDL_Color c){ SDL_FRect r={x,y,w,h}; SDL_SetRenderDrawColor(ren,c.r,c.g,c.b,c.a); SDL_RenderRect(ren,&r); }
static void txt(float x,float y,const char *s,SDL_Color c){ SDL_SetRenderDrawColor(ren,c.r,c.g,c.b,c.a); SDL_RenderDebugText(ren,x,y,s); }
static void txt_center(const char *s, float y, SDL_Color c){
    /* SDL_RenderDebugText has a fixed-size font; keep it crisp and centered. */
    float x=((float)sw-(float)strlen(s)*8.0f)*0.5f;
    if(x<2.0f)x=2.0f;
    txt(x,y,s,c);
}
static SDL_Color neon={35,220,255,255}, white={230,245,255,255}, muted={100,135,160,255}, panel={12,22,42,255};

static void shuffle_bag(void){
    for(int i=0;i<7;i++) bag[i]=i;
    for(int i=6;i>0;i--){ int j=rand()%(i+1),t=bag[i];bag[i]=bag[j];bag[j]=t; }
    bagPos=0;
}
static int next_type(void){ if(bagPos>=7) shuffle_bag(); return bag[bagPos++]; }
static void refill_queue(void){ for(int i=0;i<QN;i++) queue[i]=next_type(); }
static void pop_queue(void){ for(int i=0;i<QN-1;i++) queue[i]=queue[i+1]; queue[QN-1]=next_type(); }
static bool occupied(int type,int rot,int px,int py){
    uint16_t m=shapes[type][rot&3];
    for(int y=0;y<4;y++) for(int x=0;x<4;x++) if(m & (1u<<(15-(y*4+x)))){
        int bx=px+x, by=py+y;
        if(bx<0||bx>=BW||by>=BH) return true;
        if(by>=0 && board[by][bx]) return true;
    }
    return false;
}
static void save_best(void);
static int ultra_remaining(Uint64 now){
    if(gameMode!=2 || !started) return finalTime;
    /* Freeze elapsed time at the exact pause timestamp. SDL ticks may start at 0. */
    if(paused) now=(pauseStarted>=gameStart)?pauseStarted:gameStart;
    Uint64 elapsed=now>=gameStart?now-gameStart:0;
    if(elapsed>=120000) return 0;
    return (int)((120000-elapsed+999)/1000);
}
static void finish_game(bool won){
    if(gameOver) return;
    if(gameMode==2) finalTime=ultra_remaining(SDL_GetTicks());
    gameOver=true; victory=won;
    repeatAction=-1; keyLeftHeld=false; keyRightHeld=false; softDropHeld=false;
    moveRepeatAt=repeatStartAt=keyRepeatAt=0; lockStart=0;
    save_best();
}
static bool check_ultra_timeout(void){
    if(started && gameMode==2 && !paused && !gameOver && ultra_remaining(SDL_GetTicks())==0){
        finalTime=0; finish_game(false); return true;
    }
    return false;
}
static void recover_spawn_if_blocked(void){
    if(!occupied(cur.type,cur.rot,cur.x,cur.y)) return;
    if(gameMode==3){
        for(int y=0;y<5;y++) memset(board[y],0,sizeof(board[y]));
        /* Zen recovery is a safety mechanic: it clears five top rows without scoring. */
        snprintf(statusMessage,sizeof(statusMessage),"ZEN: TOP 5 ROWS CLEARED");
        statusUntil=SDL_GetTicks()+2200;
        if(!occupied(cur.type,cur.rot,cur.x,cur.y)) return;
    }
    finish_game(false);
}
static void spawn(void){
    cur=(Piece){queue[0],0,3,-1}; pop_queue(); holdUsed=0;
    recover_spawn_if_blocked();
    lastFall=SDL_GetTicks(); lockStart=0; lockResets=0;
}
static void load_save(void){
    FILE *f=fopen(SAVE_FILE,"rb");
    if(f){ int v=0; if(fread(&v,sizeof(v),1,f)==1 && v>=0) bestScore=v; fclose(f); }
}
static void save_best(void){
    if(score>bestScore){ bestScore=score; FILE *f=fopen(SAVE_FILE,"wb"); if(f){ fwrite(&bestScore,sizeof(bestScore),1,f); fclose(f); } }
}
static void reset_game(void){
    repeatAction=-1; keyLeftHeld=false; keyRightHeld=false; softDropHeld=false; lockStart=0; lockResets=0; pauseStarted=0; moveRepeatAt=repeatStartAt=keyRepeatAt=0;
    memset(board,0,sizeof(board)); score=lines=0; level=1; combo=-1; victory=false; finalTime=120;
    held=-1; holdUsed=0; gameOver=false; paused=false; shuffle_bag(); refill_queue();
    fallMs=700; spawn(); started=true; gameStart=SDL_GetTicks();
}
static void note_player_adjustment(bool wasGrounded){
    if(wasGrounded && lockResets<MAX_LOCK_RESETS){ lockStart=SDL_GetTicks(); lockResets++; }
}
static bool move_piece(int dx,int dy){
    if(occupied(cur.type,cur.rot,cur.x+dx,cur.y+dy)) return false;
    bool grounded=occupied(cur.type,cur.rot,cur.x,cur.y+1);
    cur.x+=dx; cur.y+=dy;
    if(dx!=0) note_player_adjustment(grounded);
    if(!occupied(cur.type,cur.rot,cur.x,cur.y+1)){ lockStart=0; lockResets=0; }
    return true;
}
static void rotate_dir(int dir){
    int nr=(cur.rot+dir+4)&3;
    const int kicks[][2]={{0,0},{-1,0},{1,0},{-2,0},{2,0},{0,-1}};
    bool grounded=occupied(cur.type,cur.rot,cur.x,cur.y+1);
    for(unsigned i=0;i<sizeof(kicks)/sizeof(kicks[0]);i++) if(!occupied(cur.type,nr,cur.x+kicks[i][0],cur.y+kicks[i][1])){
        cur.rot=nr;cur.x+=kicks[i][0];cur.y+=kicks[i][1];
        note_player_adjustment(grounded);
        if(!occupied(cur.type,cur.rot,cur.x,cur.y+1)){ lockStart=0; lockResets=0; }
        return;
    }
}
static void rotate_piece(void){ rotate_dir(1); }
static void rotate_ccw(void){ rotate_dir(-1); }
static void hold_piece(void){
    if(holdUsed||gameOver||paused) return;
    lockStart=0; lockResets=0;
    int t=cur.type;
    if(held<0){held=t;spawn();} else {cur=(Piece){held,0,3,-1};held=t;recover_spawn_if_blocked();}
    holdUsed=1;
}
static void clear_lines(void){
    int write=BH-1, cleared=0;
    for(int read=BH-1; read>=0; --read){
        bool full=true;
        for(int x=0;x<BW;x++) if(!board[read][x]){full=false;break;}
        if(full){cleared++;continue;}
        if(write!=read) memcpy(board[write],board[read],sizeof(board[0]));
        --write;
    }
    while(write>=0) memset(board[write--],0,sizeof(board[0]));
    if(cleared){
        static const int pts[5]={0,100,300,500,800};
        if(cleared>4)cleared=4;
        combo++;
        score+=pts[cleared]*level + (combo>0 ? combo*50*level : 0);
        if(cleared==4) score+=200*level; /* Tetris bonus */
        lines+=cleared; level=1+lines/10;
        fallMs=700-(level-1)*55; if(fallMs<90)fallMs=90;
        if(gameMode==1 && lines>=40){
            /* The victory overlay already displays SPRINT COMPLETE. */
            statusMessage[0]='\0'; statusUntil=0;
            finish_game(true);
        }
    } else combo=-1;
}
static void lock_piece(void){
    uint16_t m=shapes[cur.type][cur.rot];
    for(int y=0;y<4;y++)for(int x=0;x<4;x++)if(m&(1u<<(15-(y*4+x)))){
        int bx=cur.x+x,by=cur.y+y; if(by>=0&&by<BH&&bx>=0&&bx<BW)board[by][bx]=cur.type+1;
    }
    clear_lines(); spawn();
}
static void hard_drop(void){ if(gameOver||paused)return; int d=0;while(!occupied(cur.type,cur.rot,cur.x,cur.y+1)){cur.y++;d++;}score+=d*2;lock_piece(); }
static void update(void){
    if(!started || paused || gameOver){
        repeatAction=-1; keyLeftHeld=false; keyRightHeld=false; softDropHeld=false;
        return;
    }
    Uint64 now=SDL_GetTicks();
    if(check_ultra_timeout()) return;
    int keyDir=keyLeftHeld?-1:(keyRightHeld?1:0);
    if(keyDir && now>=keyRepeatAt){ move_piece(keyDir,0); keyRepeatAt=now+ARR_INTERVAL; }
    if(repeatAction!=-1 && now>=moveRepeatAt){
        move_piece(repeatAction==ACT_LEFT?-1:1,0);
        moveRepeatAt=now+ARR_INTERVAL;
    }
    if(softDropHeld && now-lastFall>=35){
        if(move_piece(0,1)){ score++; lastFall=now; }
    } else if(now-lastFall>=fallMs){
        if(!occupied(cur.type,cur.rot,cur.x,cur.y+1)) cur.y++;
        lastFall=now;
    }
    if(occupied(cur.type,cur.rot,cur.x,cur.y+1)){
        if(!lockStart)lockStart=now;
        if(now-lockStart>=LOCK_DELAY)lock_piece();
    } else { lockStart=0; lockResets=0; }
}
static int ghost_y(void){int y=cur.y;while(!occupied(cur.type,cur.rot,cur.x,y+1))y++;return y;}
static void draw_block(int x,int y,int type,bool ghost){
    float px=boardRect.x+x*cellSize, py=boardRect.y+y*cellSize;
    SDL_Color c=colors[type];
    if(ghost){c.a=75;fill(px+2,py+2,cellSize-4,cellSize-4,c);outline(px+2,py+2,cellSize-4,cellSize-4,colors[type]);}
    else {fill(px+1,py+1,cellSize-2,cellSize-2,c);fill(px+4,py+4,cellSize-8,3,(SDL_Color){255,255,255,95});}
}
static void draw_piece(Piece p,int y,bool ghost){uint16_t m=shapes[p.type][p.rot];for(int yy=0;yy<4;yy++)for(int xx=0;xx<4;xx++)if(m&(1u<<(15-(yy*4+xx))))if(p.y+yy>=0)draw_block(p.x+xx,y+yy,p.type+1,ghost);}
static void layout(void){
    float margin=6.0f, gap=3.0f;
    int usableW=sw-16, usableH=sh-250;
    if(usableW<1) usableW=1;
    if(usableH<1) usableH=1;
    int byW=usableW/BW, byH=usableH/BH;
    cellSize=byW<byH?byW:byH;
    if(cellSize<1) cellSize=1;
    float bw=BW*(float)cellSize, bh=BH*(float)cellSize, top=104.0f;
    if(top+bh>sh-90.0f && sh>120) top=(float)sh-bh-90.0f;
    if(top<28.0f) top=28.0f;
    boardRect=(SDL_FRect){((float)sw-bw)*0.5f,top,bw,bh};
    sidePanelsVisible=(sw>=390 && boardRect.x>=66 && boardRect.x+bw<=sw-66 && cellSize>=12);
    float y=boardRect.y+boardRect.h+10.0f, h=38.0f;
    float avail=(float)sw-2.0f*margin-5.0f*gap;
    if(avail<6.0f){ margin=1.0f; gap=0.0f; avail=(float)sw-2.0f; }
    if(avail<1.0f) avail=1.0f;
    float w=avail/6.0f;
    const int acts[6]={ACT_LEFT,ACT_RIGHT,ACT_ROTATE,ACT_CCW,ACT_DOWN,ACT_DROP};
    const char *labs[6]={"LEFT","RIGHT","ROT","CCW","DOWN","DROP"};
    for(int i=0;i<6;i++) buttons[i]=(Button){{margin+i*(w+gap),y,w,h},labs[i],acts[i]};
    float w3=((float)sw-2.0f*margin-10.0f)/3.0f;
    if(w3<1.0f) w3=1.0f;
    buttons[6]=(Button){{margin,y+h+6,w3,36},"HOLD",ACT_HOLD};
    buttons[7]=(Button){{margin+w3+5,y+h+6,w3,36},"PAUSE",ACT_PAUSE};
    buttons[8]=(Button){{margin+2*(w3+5),y+h+6,w3,36},"TITLE",ACT_PLAY};
}
static void cancel_repeat(void){
    repeatAction=-1;
    moveRepeatAt=0;
    repeatStartAt=0;
}
static bool point_inside_repeat_button(float x,float y){
    if(repeatAction!=ACT_LEFT && repeatAction!=ACT_RIGHT) return false;
    for(int i=0;i<9;i++) if(buttons[i].action==repeatAction){
        SDL_FRect r=buttons[i].r;
        return x>=r.x && x<=r.x+r.w && y>=r.y && y<=r.y+r.h;
    }
    return false;
}
static void action(int a){
    if(started && !paused && !gameOver && check_ultra_timeout()) return;
    if(a==ACT_PLAY){if(!started||gameOver){reset_game();victory=false;}else {save_best();started=false;paused=false;}return;}
    if(!started||gameOver)return;
    if(a==ACT_PAUSE){
        if(!paused){
            paused=true; pauseStarted=SDL_GetTicks(); softDropHeld=false;
            cancel_repeat(); keyLeftHeld=false; keyRightHeld=false; keyRepeatAt=0;
        } else {
            Uint64 now=SDL_GetTicks(), delta=now-pauseStarted;
            gameStart+=delta; lastFall+=delta; if(lockStart) lockStart+=delta;
            /* Never inherit a stale repeat deadline across a pause. */
            cancel_repeat(); keyLeftHeld=false; keyRightHeld=false; keyRepeatAt=now+DAS_DELAY;
            paused=false; pauseStarted=0;
        }
        return;
    } if(paused)return;
    switch(a){case ACT_LEFT:move_piece(-1,0);break;case ACT_RIGHT:move_piece(1,0);break;case ACT_ROTATE:rotate_piece();break;case ACT_DOWN:if(move_piece(0,1))score++;break;case ACT_DROP:hard_drop();break;case ACT_HOLD:hold_piece();break;case ACT_CCW:rotate_ccw();break;}
}
static void handle_point(float x,float y){
    /* A fresh touch always replaces the previous held touch action. */
    cancel_repeat();
    if(!started||gameOver){
        float modeY=sh*0.57f;
        if(y>=modeY-22.0f && y<=modeY+24.0f){ gameMode=(gameMode+1)%4; return; }
        /* The start prompt has its own narrow hit area; title taps no longer change mode. */
        if((y>=sh*0.42f && y<=sh*0.50f) || y>sh*0.68f) action(ACT_PLAY);
        return;
    }
    for(int i=0;i<9;i++){SDL_FRect r=buttons[i].r;if(x>=r.x&&x<=r.x+r.w&&y>=r.y&&y<=r.y+r.h){
            action(buttons[i].action);
            if(started && !paused && !gameOver && (buttons[i].action==ACT_LEFT||buttons[i].action==ACT_RIGHT)){ repeatAction=buttons[i].action; repeatStartAt=SDL_GetTicks(); moveRepeatAt=repeatStartAt+DAS_DELAY; }
            return;
        }}
    if(x<sw*0.34f)action(ACT_LEFT);else if(x>sw*0.66f)action(ACT_RIGHT);else action(ACT_ROTATE);
}
static void draw(void){
    color(5,9,22,255);SDL_RenderClear(ren);
    txt(16,18,"NEON BLOCKS",neon);
    char buf[128];
    snprintf(buf,sizeof(buf),"SCORE %d  BEST %d  LINES %d  LV %d",score,bestScore,lines,level);
    txt(8,39,buf,white);
    if(gameMode==2 && (started||gameOver)){ int remain=gameOver?finalTime:ultra_remaining(SDL_GetTicks()); if(remain<0)remain=0; snprintf(buf,sizeof(buf),"TIME %d",remain); txt(sw-70,18,buf,neon); }
    snprintf(buf,sizeof(buf),"MODE %s",mode_names[gameMode]); txt(8,57,buf,muted);
    fill(boardRect.x-3,boardRect.y-3,boardRect.w+6,boardRect.h+6,panel);
    outline(boardRect.x-3,boardRect.y-3,boardRect.w+6,boardRect.h+6,neon);
    for(int y=0;y<BH;y++)for(int x=0;x<BW;x++){float px=boardRect.x+x*cellSize,py=boardRect.y+y*cellSize;outline(px,py,cellSize,cellSize,(SDL_Color){25,45,65,255});if(board[y][x])draw_block(x,y,board[y][x],false);}
    if(started&&!gameOver){
        int gy=ghost_y(); draw_piece(cur,gy,true); draw_piece(cur,cur.y,false);
        if(lockStart && occupied(cur.type,cur.rot,cur.x,cur.y+1)){
            SDL_Color lc=((SDL_GetTicks()/90)%2)?neon:(SDL_Color){255,190,70,255};
            uint16_t lm=shapes[cur.type][cur.rot];
            for(int yy=0;yy<4;yy++)for(int xx=0;xx<4;xx++)if(lm&(1u<<(15-(yy*4+xx))))if(cur.y+yy>=0)
                outline(boardRect.x+(cur.x+xx)*cellSize+1,boardRect.y+(cur.y+yy)*cellSize+1,cellSize-2,cellSize-2,lc);
        }
    }
    float sideX=8, mini=cellSize<16?6:8;
    if(sidePanelsVisible){
        txt(sideX,boardRect.y-22,"HOLD",white);
        outline(sideX,boardRect.y-4,54,48,neon);
        if(held>=0){uint16_t hm=shapes[held][0];for(int yy=0;yy<4;yy++)for(int xx=0;xx<4;xx++)if(hm&(1u<<(15-(yy*4+xx))))fill(sideX+4+xx*mini,boardRect.y+yy*mini,mini-1,mini-1,colors[held+1]);}
        float qx=sw-62;
        txt(qx,boardRect.y-22,"NEXT",white);
        outline(qx-3,boardRect.y-4,58,5*48+8,neon);
        for(int i=0;i<QN;i++){uint16_t m=shapes[queue[i]][0];for(int yy=0;yy<4;yy++)for(int xx=0;xx<4;xx++)if(m&(1u<<(15-(yy*4+xx))))fill(qx+xx*mini,boardRect.y+yy*mini+i*48,mini-1,mini-1,colors[queue[i]+1]);}
    } else {
        const char *heldName=held<0?"EMPTY":(held==0?"I":held==1?"O":held==2?"T":held==3?"S":held==4?"Z":held==5?"J":"L");
        char compact[64];
        static const char pieceLetters[7]={'I','O','T','S','Z','J','L'};
        snprintf(compact,sizeof(compact),"HOLD %s NEXT %c %c %c",heldName,pieceLetters[queue[0]],pieceLetters[queue[1]],pieceLetters[queue[2]]);
        txt(8,boardRect.y-18,compact,muted);
    }
    for(int i=0;i<9;i++){SDL_FRect r=buttons[i].r;fill(r.x,r.y,r.w,r.h,(SDL_Color){15,35,58,255});outline(r.x,r.y,r.w,r.h,neon);txt(r.x+5,r.y+r.h/2-4,buttons[i].label,white);}
    if(!started||gameOver||paused){
        SDL_FRect shade={0,0,(float)sw,(float)sh};fill(0,0,sw,sh,(SDL_Color){0,0,0,175});
        const char *title=!started?"NEON BLOCKS":(gameOver?(victory?"YOU WIN!":"GAME OVER"):"PAUSED");
        const char *prompt=!started?"TAP TO START":(gameOver?"TAP TO PLAY AGAIN":"TAP PAUSE TO RESUME");
        txt_center(title,sh*0.39f,neon);
        txt_center(prompt,sh*0.46f,white);
        if(gameOver){
            snprintf(buf,sizeof(buf),"FINAL SCORE %d",score); txt_center(buf,sh*0.50f,white);
            if(victory) txt_center("SPRINT COMPLETE!",sh*0.54f,neon);
            if(gameMode==2){snprintf(buf,sizeof(buf),"TIME %d",finalTime);txt_center(buf,sh*0.56f,white);}
        }
        if(!started){
            txt_center("TAP MODE NAME OR PRESS M",sh*0.52f,muted);
            txt_center(mode_names[gameMode],sh*0.57f,neon);
        }
    }
    if(started && !gameOver && !paused){
        txt(8,76,"HOLD C   ROTATE X/Z   DROP SPACE",muted);
        if(statusMessage[0] && SDL_GetTicks()<statusUntil) txt_center(statusMessage,boardRect.y+boardRect.h-18,neon);
    }
    SDL_RenderPresent(ren);
}
int main(int argc,char **argv){
    (void)argc;(void)argv; srand((unsigned)time(NULL)); load_save();
    if(!SDL_Init(SDL_INIT_VIDEO)){fprintf(stderr,"SDL_Init failed: %s\n",SDL_GetError());return 1;}
    win=SDL_CreateWindow("NEON BLOCKS",480,800,SDL_WINDOW_RESIZABLE);
    if(!win){fprintf(stderr,"SDL_CreateWindow failed: %s\n",SDL_GetError());SDL_Quit();return 1;}
    ren=SDL_CreateRenderer(win,NULL);
    if(!ren){fprintf(stderr,"SDL_CreateRenderer failed: %s\n",SDL_GetError());SDL_DestroyWindow(win);SDL_Quit();return 1;}
    SDL_GetWindowSize(win,&sw,&sh);layout();
    while(running){SDL_Event e;while(SDL_PollEvent(&e)){
        if(e.type==SDL_EVENT_QUIT)running=false;
        else if(e.type==SDL_EVENT_WINDOW_RESIZED){sw=e.window.data1;sh=e.window.data2;layout();}
        else if(e.type==SDL_EVENT_FINGER_DOWN){
            float fx=e.tfinger.x*sw,fy=e.tfinger.y*sh;
            handle_point(fx,fy);
            trackedFingerActive=true; trackedFingerId=e.tfinger.fingerID;
            trackedMouseActive=false;
            for(int i=0;i<9;i++){SDL_FRect r=buttons[i].r;if(fx>=r.x&&fx<=r.x+r.w&&fy>=r.y&&fy<=r.y+r.h&&buttons[i].action==ACT_DOWN)softDropHeld=true;}
        }
        else if(e.type==SDL_EVENT_FINGER_MOTION && trackedFingerActive && e.tfinger.fingerID==trackedFingerId){
            float fx=e.tfinger.x*sw,fy=e.tfinger.y*sh;
            if(repeatAction!=-1 && !point_inside_repeat_button(fx,fy)) cancel_repeat();
        }
        else if(e.type==SDL_EVENT_FINGER_UP && trackedFingerActive && e.tfinger.fingerID==trackedFingerId){
            softDropHeld=false; cancel_repeat(); trackedFingerActive=false;
        }
        else if(e.type==SDL_EVENT_MOUSE_BUTTON_DOWN){
            handle_point(e.button.x,e.button.y); trackedMouseActive=true; trackedFingerActive=false;
            for(int i=0;i<9;i++){SDL_FRect r=buttons[i].r;if(e.button.x>=r.x&&e.button.x<=r.x+r.w&&e.button.y>=r.y&&e.button.y<=r.y+r.h&&buttons[i].action==ACT_DOWN)softDropHeld=true;}
        }
        else if(e.type==SDL_EVENT_MOUSE_MOTION && trackedMouseActive){
            if(repeatAction!=-1 && !point_inside_repeat_button(e.motion.x,e.motion.y)) cancel_repeat();
        }
        else if(e.type==SDL_EVENT_MOUSE_BUTTON_UP){softDropHeld=false;cancel_repeat();trackedMouseActive=false;}
        else if(e.type==SDL_EVENT_KEY_UP){
            if(e.key.key==SDLK_DOWN)softDropHeld=false;
            if(e.key.key==SDLK_LEFT)keyLeftHeld=false;
            if(e.key.key==SDLK_RIGHT)keyRightHeld=false;
        }
        else if(e.type==SDL_EVENT_KEY_DOWN){SDL_Keycode k=e.key.key;if(k==SDLK_ESCAPE)running=false;else if(k==SDLK_M && !started)gameMode=(gameMode+1)%4;else if(k==SDLK_LEFT){action(ACT_LEFT);keyLeftHeld=true;keyRightHeld=false;keyRepeatAt=SDL_GetTicks()+DAS_DELAY;}else if(k==SDLK_RIGHT){action(ACT_RIGHT);keyRightHeld=true;keyLeftHeld=false;keyRepeatAt=SDL_GetTicks()+DAS_DELAY;}else if(k==SDLK_UP||k==SDLK_X)action(ACT_ROTATE);else if(k==SDLK_Z)action(ACT_CCW);else if(k==SDLK_DOWN){softDropHeld=true;}else if(k==SDLK_SPACE)action(ACT_DROP);else if(k==SDLK_C)action(ACT_HOLD);else if(k==SDLK_P)action(ACT_PAUSE);else if(k==SDLK_RETURN)action(ACT_PLAY);}
    }update();draw();SDL_Delay(16);}
    cancel_repeat(); softDropHeld=false; keyLeftHeld=false; keyRightHeld=false;
    save_best(); SDL_DestroyRenderer(ren);SDL_DestroyWindow(win);SDL_Quit();return 0;
}
