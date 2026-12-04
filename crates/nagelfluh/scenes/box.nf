in = given (p: (Num, Num, Num), t: Num);
size = (1.0, 0.5, 0.25);
q = abs in.p - size;
provide length (max q 0.0) + min (max q.0 (max q.1 q.2)) 0.0
