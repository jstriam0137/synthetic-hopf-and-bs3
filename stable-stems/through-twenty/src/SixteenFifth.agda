{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module SixteenFifth where

-- There is no 3-torsion in π₂₁(S⁵). Lift to the cubic fibre, then
-- the two-letter stage, and use the binary bound on the rim fibre.

open import Cubical.Foundations.Prelude
open import PrimaryHeight using (cancel)

private module FifthCubicLift where
  -- The two-letter stage covers all ternary classes on S⁵ in degree 21.
  open import Cubical.Foundations.Isomorphism using (Iso)
  open import Cubical.HITs.Sn using (S₊∙)
  import Cubical.HITs.PropositionalTruncation as T
  open import Cubical.Homotopy.Loopspace using (Ω)
  open import Cubical.Homotopy.Group.Base using (π'Gr; π'∘∙Hom)
  open import Cubical.Algebra.Group.Morphisms using (IsGroupHom; isInIm; isInKer)
  open import Cubical.Algebra.Group.MorphismProperties using (GroupIso→GroupHom; GroupIso→GroupEquiv; invGroupIso)
  open import StemSeven.JamesReading using (module M)
  open import StemSeven.TorsionTransfer using (inverse)
  open import SevenFibreHopf using (module Adj)
  open import ThreeByThree using (send; Period)
  open import PeriodCharts using (along)
  open import RelativeMultiple using (Killed)
  open import FifthCubicInvariant using (James; Agreement; exists)
  open import FifthCubicFibre using (Over)
  import TorsionLifts as D
  import FifthCubicBridge as Bridge

  module V = M.InDegree 19
  G = π'Gr 20 (S₊∙ 5)

  module Given (low : Killed 2 (π'Gr 20 (S₊∙ 13))) (high : Killed 2 (π'Gr 21 (S₊∙ 13))) where
    private
      module A = Adj (S₊∙ 12)
      G' = π'Gr 19 (Ω (S₊∙ 5))
      H = π'Gr 19 (Ω (S₊∙ 13))
      w = inverse 3 2 2 1 refl
      d = GroupIso→GroupHom (invGroupIso V.adj)

      module On (h : James) (a : Agreement h) (s : Over h) (e : Bridge.On.Base h a s) where
        module B = Bridge.On.By h a s e
        module Q = B.F
        p = Q.fib→A 19
        r = Q.A→B 19
        j = π'∘∙Hom 19 B.j
        module L = D.Bound (Q.B→fib 19) p (Q.Ker-fib→A⊂Im-B→fib 19)
          3 1 2 w (along 2 (GroupIso→GroupEquiv (invGroupIso (A.adj 20))) high)

        abstract
          vanishes : (y : fst G') → Period 3 G' y → isInKer r y
          vanishes y u = cancel {H} 3 2 w _ (send {n = 3} r y u)
            (along 2 (GroupIso→GroupEquiv (invGroupIso (A.adj 19))) low _)

          lifts : (x : fst G) → Period 3 G x → D.Lift 3 V.realize x
          lifts x t = T.rec T.squash₁ (λ { (v , q , r') →
            T.map (λ { (z , u , k) → z , u ,
              cong (Iso.fun (fst V.adj)) (sym (B.same 19 z) ∙ cong (fst p) k ∙ r') ∙ Iso.sec (fst V.adj) x })
              (D.lift j 3 (B.J.divides-full 16 1 refl) v q) })
            (L.raise (fst d x) (send {n = 3} d x t)
              (Q.Ker-A→B⊂Im-fib→A 19 _ (vanishes _ (send {n = 3} d x t))))

    abstract
      lift-three : (x : fst G) → Period 3 G x → D.Lift 3 V.realize x
      lift-three x t = T.rec T.squash₁ (λ { (h , a) → T.rec T.squash₁
        (λ { (s , e) → On.lifts h a s e x t }) (Bridge.On.marked h a) }) exists

private module SixteenFourth where
  -- The suspension image of π₂₀(S⁴) has no 3-torsion.

  open import Cubical.Data.Int.Base using (pos)
  open import StemThree.TwoPrimaryReadout using (multiply)

  private module FiniteThird where
    -- For a group of finite exponent with no order-nine element,
    -- the ternary torsion of every image comes from ternary torsion.
    open import Cubical.Data.Nat using (ℕ; suc; _·_; ·-identityˡ; ·-identityʳ; ·-comm)
    open import Cubical.Data.Nat.Order using (_≤_; ≤-refl; ≤-trans; ≤-suc; pred-≤-pred; ≤-·ˡ; ≤-reflexive; ≤0→≡0)
    open import Cubical.Data.Sigma using (_×_)
    open import Cubical.Tactics.NatSolver using (solveℕ!)
    open import Cubical.Algebra.Group.Base using (Group₀; GroupStr)
    open import Cubical.Algebra.Group.Morphisms using (GroupHom; isInKer)
    open import Cubical.Algebra.Group.ZAction using (_ℤ[_]·_; homPresℤ·; rUnitℤ·)
    open import StemSeven.TorsionTransfer using (Inverse; inverse)
    open import ThreeByThree using (Period)
    open import PrimeTransfer using (Reduced)

    private
      data Residue : ℕ → Type₀ where
        first : (k : ℕ) → Residue (k · 3)
        second : (k : ℕ) → Residue (suc (k · 3))
        third : (k : ℕ) → Residue (suc (suc (k · 3)))

      shift : {n : ℕ} → Residue n → Residue (suc (suc (suc n)))
      shift (first k) = first (suc k)
      shift (second k) = second (suc k)
      shift (third k) = third (suc k)

      cases : (n : ℕ) → Residue n
      cases 0 = first 0
      cases 1 = second 0
      cases 2 = third 0
      cases (suc (suc (suc n))) = shift (cases n)

      abstract
        smaller : (k : ℕ) → k ≤ suc (k · 3)
        smaller k = ≤-suc (≤-trans (≤-reflexive (sym (·-identityʳ k)))
          (≤-·ˡ (≤-suc (≤-suc ≤-refl))))

        unit : (k : ℕ) → Inverse 3 (suc (suc (k · 3)))
        unit k = inverse 3 (suc (suc (k · 3))) 2 (suc (2 · k)) solveℕ!

    module At {G : Group₀} (r : Reduced 3 G) where
      private
        Multiple : fst G → Type₁
        Multiple x = Σ[ k ∈ ℕ ] Inverse 3 k × Period 3 G (pos k ℤ[ G ]· x)

        abstract
          prime : (x : fst G) (d : ℕ) → Inverse 3 d → Period d G x → Multiple x
          prime x d i e = d , i , cong (pos 3 ℤ[ G ]·_) e ∙ rUnitℤ· G (pos 3)

          divide : (x : fst G) → Multiple (pos 3 ℤ[ G ]· x) → Multiple x
          divide x (k , i , p) = k , i , r _ (cong (pos 3 ℤ[ G ]·_)
            (sym (multiply G x 3 k) ∙ cong (λ j → pos j ℤ[ G ]· x) (·-comm 3 k) ∙ multiply G x k 3) ∙ p)

          peel : (b d : ℕ) → d ≤ b → (x : fst G) → Period (suc d) G x → Multiple x
          peel 0 d e x t = prime x 1 (inverse 3 1 1 0 refl)
            (subst (λ j → Period (suc j) G x) (≤0→≡0 e) t)
          peel (suc b) d e x t with cases d
          ... | first k = prime x _ (inverse 3 (suc (k · 3)) 1 k (·-identityˡ _)) t
          ... | second k = prime x _ (unit k) t
          ... | third k = divide x (peel b k (≤-trans (smaller k) (pred-≤-pred e))
              (pos 3 ℤ[ G ]· x) (sym (multiply G x (suc k) 3) ∙ t))

      abstract
        image : {H : Group₀} (f : GroupHom G H)
          (zero : (x : fst G) → Period 3 G x → isInKer f x)
          (d : ℕ) (x : fst G) → Period (suc d) G x → Period 3 H (fst f x) → isInKer f x
        image {H} f zero d x p e = read (peel d d ≤-refl x p)
          where
          read : Multiple x → isInKer f x
          read (k , i , q) = cancel {H} 3 k i _ e
            (sym (homPresℤ· f x (pos k)) ∙ zero _ q)

  open import Cubical.Foundations.Equiv using (invEq; secEq)
  open import Cubical.HITs.Sn using (S₊∙)
  import Cubical.HITs.SetTruncation as ST
  import Cubical.HITs.PropositionalTruncation as T
  open import Cubical.Homotopy.Group.Base using (π'Gr; π'-comm; 1π')
  open import Cubical.Algebra.Group.Base using (GroupStr)
  open import Cubical.Algebra.Group.Morphisms using (IsGroupHom; isInIm; isInKer)
  open import Cubical.Algebra.Group.MorphismProperties using (compGroupHom)
  open import Cubical.Algebra.Group.ZAction using (_ℤ[_]·_; homPresℤ·)
  open import UnstableClient using (eleven-five)
  open import StemSeven.TorsionTransfer using (inverse; module Torsion)
  open import ThreeByThree using (send; Period)
  open import PeriodCharts using (period; along; both)
  open import RelativeMultiple using (Killed)
  open import SixteenProducts using (E₄; E₃; E²; H)
  open import ThirteenOctonionic using (twenty-seven)
  open import ThirteenAlphaBeta using (low; low-three)
  open import TenthUnstable using (β₁₀)
  import AlphaBetaSubgroup as Mark
  import AlphaBetaFive as Five
  import ThirteenOddSpheres as Odd
  import TernaryLine

  import SixteenProducts
  import SixteenThird as D
  import SixteenThirdFinite as Fin
  import BetaOne as B
  import UnstableQuaternion as Split
  import CayleyDicksonPointedProjection as Hopf
  open IsGroupHom

  G = π'Gr 20 (S₊∙ 5)

  private
    module Q = Split.Given Hopf.projection-pointed Hopf.Q.fibre-merely-pointed-sphere 18
    module X = GroupStr (snd G)
    module A = SixteenProducts.At (along 2 eleven-five (period 1 1))
    module V = TernaryLine.At (π'Gr 17 (S₊∙ 5)) (π'-comm 16 {A = S₊∙ 5})
    module S = TernaryLine.At D.G D.comm
    module U = TernaryLine.At Q.B (π'-comm 18 {A = S₊∙ 7})
    f = compGroupHom D.map E²
    g = compGroupHom Q.post E₄
    module Z = FiniteThird.At {D.G} D.reduced
    module R = Torsion G (π'-comm 19 {A = S₊∙ 5}) 2

    abstract
      small : isInKer E² D.generator
      small = V.Read.kills f Odd.Five.chart Five.second Five.three Mark.five
        (A.small (B.α₁ 0) (B.three 0) D.Basis.α Five.β₈)
        Odd.Five.generator Odd.Five.three

      kills : (x : fst D.G) → Period 3 D.G x → isInKer E² x
      kills = S.Read.kills E² D.chart D.generator D.three D.nonzero small

      reflects : (x : fst D.G) → Period 3 G (fst E² x) → isInKer E² x
      reflects x t = T.rec (ST.squash₂ _ _) (λ { (d , a) → Z.image E² kills d x (a x) t }) Fin.exponent

      six : Killed 6 Q.B
      six = along 6 twenty-seven (both 6 (period 2 2) (period 1 3))

      large : (x : fst Q.B) → Period 2 G (fst g x)
      large x = sym (homPresℤ· g x (pos 2))
        ∙ U.Read.kills g Odd.Seven.chart low low-three Mark.seven
          (A.large (B.α₁ 2) (B.three 2) Hopf.projection-pointed β₁₀)
          _ (sym (multiply Q.B x 3 2) ∙ six x)

      reduce : (a : fst Q.B) (x : fst D.G) →
        Period 3 G (fst g a X.· fst E² x) → (fst g a X.· fst E² x) ≡ 1π' 21
      reduce a x t = cancel {G} 3 2 (inverse 3 2 2 1 refl) _ t
        (double ∙ reflects y (subst (Period 3 G) double (send {n = 3} R.scale _ t)))
        where
        y : fst D.G
        y = pos 2 ℤ[ D.G ]· x
        double : fst R.scale (fst g a X.· fst E² x) ≡ fst E² y
        double = pres· (snd R.scale) _ _ ∙ cong (X._· fst R.scale (fst E² x)) (large a)
          ∙ X.·IdL _ ∙ sym (homPresℤ· E² x (pos 2))

  abstract
    killed : (x : fst G) → Period 3 G x → isInIm E₄ x → x ≡ 1π' 21
    killed x t = T.rec (ST.squash₂ _ _) λ { (z , p) →
      let a , y = invEq (fst Q.splitting) z
          q = sym (pres· (snd E₄) (fst Q.post a) (fst E₃ y))
            ∙ cong (fst E₄) (sym (Q.formula a y) ∙ secEq (fst Q.splitting) z) ∙ p
      in sym q ∙ reduce a y (subst (Period 3 G) (sym q) t) }

open import Cubical.HITs.Sn using (S₊∙)
import Cubical.HITs.SetTruncation as ST
import Cubical.HITs.PropositionalTruncation as T
open import Cubical.Homotopy.Group.Base using (π'Gr; 1π')
open import Cubical.Algebra.Group.Morphisms using (isInIm; isInKer)
open import StemSeven.JamesReading using (module M)
open import StemSeven.TorsionTransfer using (inverse)
open import ThreeByThree using (send; Period)
open import RelativeMultiple using (Killed)
open import PeriodCharts using (along; period; both)
open import ChosenCharts using (module All)
open import EighthClassification using (eighth-stem)
open FifthCubicLift using (G; module V; module Given)
open import SixteenProducts using (E₄)
import RimBound19
import RimProjection

private
  module A = All RimProjection.complete
  abstract
    low : Killed 2 (π'Gr 20 (S₊∙ 13))
    low = along 2 (eighth-stem 3) (both 2 (period 1 1) (period 1 1))

    high : Killed 2 (π'Gr 21 (S₊∙ 13))
    high = along 2 (A.nine 2) (both 2 (period 1 1) (both 2 (period 1 1) (period 1 1)))

  module U = Given low high
  J₂ = π'Gr 19 M.stage
  δ = M.Q.B→fib 18
  F = π'Gr 18 M.Q.fib

  abstract
    zero : (x : fst J₂) → Period 3 J₂ x → isInKer δ x
    zero x t = cancel {F} 3 2048 (inverse 3 2048 2 1365 refl) _
      (send {n = 3} δ x t) (RimBound19.killed _)

    descends : (x : fst G) → Period 3 G x → isInIm E₄ x
    descends x t = T.rec T.squash₁ (λ { (v , q , r) → T.map
      (λ { (y , p) → y , sym (V.realize-bottom y) ∙ cong (fst V.realize) p ∙ r })
      (M.Q.Ker-B→fib⊂Im-A→B 18 v (zero v q)) }) (U.lift-three x t)

abstract
  vanishes : (x : fst G) → Period 3 G x → x ≡ 1π' 21
  vanishes x t = SixteenFourth.killed x t (descends x t)
