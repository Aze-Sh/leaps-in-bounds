import SC329
import P329x749
namespace M329
set_option maxHeartbeats 600000000
set_option maxRecDepth 180000
def z1381p0 : Query := first data1381
def z1381p1 : Query := takeCol data1381 164 4279 z1381p0 92
def z1381p2 : Query := takeCol data1381 164 4279 z1381p1 100
def z1381p3 : Query := skipCol z1381p1 100
def z1381p4 : Query := skipCol z1381p0 92
def z1381p5 : Query := takeCol data1381 164 4279 z1381p4 86
def z1381p6 : Query := skipCol z1381p4 86
def z1381p7 : Query := takeCol data1381 164 4279 z1381p6 87
def z1381p8 : Query := skipCol z1381p6 87
def z1381p9 : Query := takeCol data1381 164 4279 z1381p8 94
def z1381p10 : Query := takeCol data1381 164 4279 z1381p9 100
def z1381p11 : Query := skipCol z1381p9 100
def z1381p12 : Query := skipCol z1381p8 94
def z1381p13 : Query := takeCol data1381 164 4279 z1381p12 95
def z1381p14 : Query := skipCol z1381p12 95
def z1381p15 : Query := takeCol data1381 164 4279 z1381p14 26
def z1381p16 : Query := skipCol z1381p14 26
def z1381p17 : Query := takeCol data1381 164 4279 z1381p16 90
def z1381p18 : Query := skipCol z1381p16 90
def z1381p19 : Query := takeCol data1381 164 4279 z1381p18 100
def z1381p20 : Query := skipCol z1381p18 100
def z1381p21 : Query := takeCol data1381 164 4279 z1381p20 31
def z1381p22 : Query := skipCol z1381p20 31
def z1381p23 : Query := takeCol data1381 164 4279 z1381p22 106
def z1381p24 : Query := skipCol z1381p22 106
def z1381p25 : Query := takeCol data1381 164 4279 z1381p24 96
def z1381p26 : Query := skipCol z1381p24 96
def z1381p27 : Query := takeCol data1381 164 4279 z1381p26 127
def z1381p28 : Query := skipCol z1381p26 127
def z1381p29 : Query := takeCol data1381 164 4279 z1381p28 88
def z1381p30 : Query := skipCol z1381p28 88
end M329
