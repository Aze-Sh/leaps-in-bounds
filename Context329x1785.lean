import SC329
import P329x833
namespace M329
set_option maxHeartbeats 600000000
set_option maxRecDepth 180000
def z1785p0 : Query := first data1785
def z1785p1 : Query := takeCol data1785 196 4582 z1785p0 140
def z1785p2 : Query := takeCol data1785 196 4582 z1785p1 40
def z1785p3 : Query := skipCol z1785p1 40
def z1785p4 : Query := takeCol data1785 196 4582 z1785p3 186
def z1785p5 : Query := skipCol z1785p3 186
def z1785p6 : Query := takeCol data1785 196 4582 z1785p5 161
def z1785p7 : Query := skipCol z1785p5 161
def z1785p8 : Query := takeCol data1785 196 4582 z1785p7 120
def z1785p9 : Query := skipCol z1785p7 120
def z1785p10 : Query := skipCol z1785p0 140
def z1785p11 : Query := takeCol data1785 196 4582 z1785p10 40
def z1785p12 : Query := skipCol z1785p10 40
def z1785p13 : Query := takeCol data1785 196 4582 z1785p12 76
def z1785p14 : Query := skipCol z1785p12 76
def z1785p15 : Query := takeCol data1785 196 4582 z1785p14 159
def z1785p16 : Query := skipCol z1785p14 159
def z1785p17 : Query := takeCol data1785 196 4582 z1785p16 195
def z1785p18 : Query := skipCol z1785p16 195
def z1785p19 : Query := takeCol data1785 196 4582 z1785p18 129
def z1785p20 : Query := skipCol z1785p18 129
def z1785p21 : Query := takeCol data1785 196 4582 z1785p20 124
def z1785p22 : Query := skipCol z1785p20 124
def z1785p23 : Query := takeCol data1785 196 4582 z1785p22 128
def z1785p24 : Query := skipCol z1785p22 128
def z1785p25 : Query := takeCol data1785 196 4582 z1785p24 166
def z1785p26 : Query := skipCol z1785p24 166
def z1785p27 : Query := takeCol data1785 196 4582 z1785p26 177
def z1785p28 : Query := skipCol z1785p26 177
def z1785p29 : Query := takeCol data1785 196 4582 z1785p28 131
def z1785p30 : Query := skipCol z1785p28 131
def z1785p31 : Query := takeCol data1785 196 4582 z1785p30 135
def z1785p32 : Query := skipCol z1785p30 135
def z1785p33 : Query := takeCol data1785 196 4582 z1785p32 104
def z1785p34 : Query := skipCol z1785p32 104
end M329
