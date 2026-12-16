import ctypes, os, time

class Info(ctypes.Structure):
    _fields_=[('size',ctypes.c_ulong),('load',ctypes.c_ulong)]+[(i,ctypes.c_ulonglong) for i in ('mem','avail','pf','apf','vm','avm','ex')]

class Metrics(ctypes.Structure):
    _fields_=[('cb',ctypes.c_ulong),('PageFaultCount',ctypes.c_ulong)]+[(i,ctypes.c_size_t) for i in ('PeakWorkingSetSize','WorkingSetSize','QuotaPeakPagedPoolUsage','QuotaPagedPoolUsage','QuotaPeakNonPagedPoolUsage','QuotaNonPagedPoolUsage','PagefileUsage','PeakPagefileUsage','PrivateUsage')]

def use():
    x=Info()
    x.size=ctypes.sizeof(x)
    if not ctypes.windll.kernel32.GlobalMemoryStatusEx(ctypes.byref(x)):raise OSError()
    y=Metrics()
    y.cb=ctypes.sizeof(y)
    handle=ctypes.windll.kernel32.GetCurrentProcess()
    if not ctypes.windll.psapi.GetProcessMemoryInfo(ctypes.c_void_p(handle),ctypes.byref(y),y.cb):raise OSError()
    return x.load,x.avail>>20,y.WorkingSetSize>>20,y.PrivateUsage>>20

if __name__=='__main__':
    print(use())
