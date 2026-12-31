# Evaluating the length polynomial at four

The [fixed histogram](README.md) gives a product $UV=R$ of polynomials with nonnegative integer coefficients and $U_0=V_0=1$. We show that **one factor must be $1$ or $1+t$**. Only the value of $R$ at four and its first five coefficients are needed.

## Six possible values

Swap the factors if necessary so that $d=U(4)\le V(4)$. The coefficients of $R$ in increasing degree and its value at four are

$$
R=(1,2,3,6,5,5,8,9,8,9,10,10,16,14,4),
$$

$$
R(4)=2337200825=5^2\cdot31\cdot457\cdot6599.
$$

Trial division through 81 verifies the primes. Since $d$ divides $R(4)$ and $d^2\le R(4)$, we have $d\le48344$. Also $d\equiv1\pmod{4}$. The primes 31 and 6599 are both 3 modulo 4, while 5 and 457 are 1 modulo 4. Thus 31 and 6599 would have to occur together, but their product exceeds the bound. This leaves only

$$
d\in\lbrace 1,5,25,457,2285,11425\rbrace.
$$

## Four exclusions

Write $(x,y,z)=(U_1,U_2,U_3)$ and $(X,Y,Z)=(V_1,V_2,V_3)$. Comparing degrees one through three gives

$$
x+X=2,\quad y+Y+xX=3,\quad z+Z+xY+yX=6.
$$

At degree four, nonnegativity of $U_4$ and $V_4$ gives

$$
xZ+yY+zX\le5.
$$

On the other hand,

$$
d\equiv1+4x+16y+64z\pmod{256}.
$$

Reducing first modulo 16 and then modulo 64 determines $x$ and $y$ whenever possible, since $x\le2$ and $y\le3$.

- **2285.** The residue 13 modulo 16 would require $x=3$.
- **457.** The residue 9 modulo 64 gives $x=2$ and $y=0$. Hence $X=0$, $Y=3$ and $z=Z=0$. This gives residue 9 modulo 256, whereas $457\equiv201\pmod{256}$.
- **25.** We get $x=2$, $y=1$, $X=0$ and $Y=2$. Since $z+Z=2$, the residue modulo 256 forces $z=0$ and $Z=2$. Then $xZ+yY+zX=6$.
- **11425.** We get $x=0$, $y=2$, $X=2$ and $Y=1$. Again $z+Z=2$. Now $11425\equiv161\pmod{256}$ forces $z=2$ and $Z=0$, giving $xZ+yY+zX=6$.

Thus $d=1$ or $d=5$. Nonnegativity and $U_0=1$ give $U=1$ or $U=1+t$. Dividing $R$ by these factors gives $R$ and $T$, respectively, where

$$
T=(1,1,2,4,1,4,4,5,3,6,4,6,10,4).
$$

Interchanging the two factors gives all four ordered possibilities.

AI agents derived and checked this supplementary argument. The [Lean proof of the minimum](lean/README.md) uses a separate coefficient search.
