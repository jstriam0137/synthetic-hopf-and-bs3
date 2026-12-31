{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality #-}
module NineteenThirdTernary where

-- The normalized third James invariant identifies the full
-- 3-primary subgroup of π₂₂(S³) with the marked line in π₂₂(S⁷).

private module HopfPrimaryTransfer where
  -- Transport a chosen primary chart on S³ to S² and S⁴. The second
  -- transport is suspension itself whenever the complementary S⁷ group
  -- has exponent coprime to p.
  open import Cubical.Foundations.Prelude
  open import Cubical.Foundations.Pointed
  open import Cubical.Data.Nat using (ℕ; suc)
  open import Cubical.HITs.Sn.Base using (S₊∙)
  open import Cubical.Homotopy.Group.Base using (π'Gr; π'∘∙Hom; π'-comm)
  open import Cubical.Homotopy.Group.SuspensionMap using (suspMapπ'Hom)
  open import Cubical.Algebra.Group.Base using (Group₀; GroupStr)
  open import Cubical.Algebra.Group.DirProd using (DirProd)
  open import Cubical.Algebra.Group.Morphisms using (IsGroupHom; GroupEquiv)
  open import Cubical.Algebra.Group.MorphismProperties using (GroupEquiv→GroupHom; compGroupEquiv)
  open import StemSeven.TorsionTransfer using (module Torsion; Inverse)
  open import RelativeMultiple using (Killed)
  open import MultipleLift using (Divides; module By)
  open import PrimeTransfer using (Reduced; module Along)
  import PrimarySummand

  module At (n p : ℕ) where
    G = π'Gr (suc n) (S₊∙ 3)
    L = π'Gr (suc n) (S₊∙ 2)
    R = π'Gr (suc (suc n)) (S₊∙ 4)
    U = π'Gr (suc (suc n)) (S₊∙ 7)
    E = suspMapπ'Hom {A = S₊∙ 3} (suc n)
    c = π'-comm n {A = S₊∙ 3}
    l = π'-comm n {A = S₊∙ 2}
    r = π'-comm (suc n) {A = S₊∙ 4}
    module Primary = Torsion G c p using (group)
    module Two = Torsion L l p using (group)
    module Four = Torsion R r p using (group)
    private module W = GroupStr (snd R)

    module With (A : Group₀) (small : Reduced p G) (mark : GroupEquiv A Primary.group) where
      module Complex (hopf : GroupEquiv G L) where
        private module D = Along p c l (GroupEquiv→GroupHom hopf) (By.equivalence p hopf) small
        open D public using (equivalence; reduce) renaming (target to reduced)

        chart : GroupEquiv A Two.group
        chart = compGroupEquiv mark equivalence

        at : (x : fst A) → fst (fst (fst chart) x) ≡ fst (fst hopf) (fst (fst (fst mark) x))
        at x = refl

      module Quaternionic (q : S₊∙ 7 →∙ S₊∙ 4) (e : GroupEquiv (DirProd U G) R)
        (formula : (x : fst U) (y : fst G) → fst (fst e) (x , y) ≡
          fst (π'∘∙Hom (suc (suc n)) q) x W.· fst E y)
        (m : ℕ) (u : Inverse p m) (k : Killed m U) where
        abstract
          square : Divides p E
          square = PrimarySummand.At.along p {U} {G} m u k e E λ x →
            formula _ x ∙ cong (W._· fst E x)
              (IsGroupHom.pres1 (snd (π'∘∙Hom (suc (suc n)) q))) ∙ W.·IdL _

        private module D = Along p c r E square small
        open D public using (equivalence; reduce) renaming (target to reduced)

        chart : GroupEquiv A Four.group
        chart = compGroupEquiv mark equivalence

        at : (x : fst A) → fst (fst (fst chart) x) ≡ fst E (fst (fst (fst mark) x))
        at x = refl

private module NineteenThirdComparison where
  -- Orient the order-three line in π₂₂(S³) by its image in π₂₂(S⁷).
  -- Only the component of a normalized third James invariant is needed
  -- to select the homomorphism, and hence its inverse on primary groups.

  open import Cubical.Foundations.Prelude
  open import Cubical.HITs.Sn.Base using (S₊∙)
  import Cubical.HITs.PropositionalTruncation as T
  import Cubical.HITs.SetTruncation as S
  open import PrimeTransfer using (Reduced; module Along)

  private module ThirdCubicTwentyOne where
    -- The comparison through degree 20 suffices to divide π₂₁ of the
    -- cubic James fibre by 3. The next group of the model sphere S⁵
    -- has exponent two. Its preceding group has no element of order nine.
    open import Cubical.Foundations.Pointed
    open import Cubical.Data.Int.Base using (pos)
    import Cubical.HITs.Truncation as Tr
    open import Cubical.Homotopy.Connected
    open import Cubical.Homotopy.Group.Base using (π'; π'Gr; π'∘∙Hom; π'-comm)
    open import Cubical.Homotopy.Group.LES using (module π'LES)
    open import Cubical.Algebra.Group.Base using (GroupStr)
    open import Cubical.Algebra.Group.Morphisms using (IsGroupHom)
    open import Cubical.Algebra.Group.MorphismProperties using (compGroupHom; GroupIso→GroupEquiv; invGroupIso)
    open import Cubical.Algebra.Group.ZAction using (_ℤ[_]·_; homPresℤ·)
    open import ThreeByThree using (send; Reflects)
    open import RelativeMultiple using (Divisible; Killed)
    open import MultipleLift using (Divides; module By)
    open import PeriodCharts using (times)
    open import ThirdCubicBridge using (Higher; Model; models; module ModelAt)
    open import ThirdCubicInvariant using (James; Agreement)
    open import ThirdCubicLifting using (module L; module A; module B)
    import ThirdCubicFibre as C
    import DivisibleExtension
    import DivisionRange
    import FibreLiftingSquare

    W = π'Gr 19 (S₊∙ 5)
    Z = π'Gr 20 (S₊∙ 5)

    Projection : James → Type₀
    Projection h = Divides 3 (compGroupHom (π'LES.fib→A h 19) (A.up 19))

    module At (h : James) (a : Agreement h) (low : Reduced 3 W) (two : Killed 2 Z)
      (projection : Projection h) where
      module F = π'LES h
      private
        module On (m : Model) (s : C.Over h) where
          module M = ModelAt m using (module Into; X; Y; first; onto; proj; q; reflect; right)
          module J = M.Into h a s using (module Chosen; module J)
          module K = J.J
          q = π'∘∙Hom 19 M.q

          abstract
            source : Reduced 3 (π'Gr 19 M.X)
            source x t = M.reflect 16 (times {Z} 3 2 two) _ t (homPresℤ· q x (pos 3)
              ∙ low _ (cong (pos 3 ℤ[ W ]·_) (sym (homPresℤ· q x (pos 3)))
                ∙ send {n = 3} q _ t))

            stage : Divisible 3 (π'Gr 20 M.Y)
            stage = DivisibleExtension.quotient 3 (π'∘∙Hom 20 M.proj) (M.onto 17) λ x →
              T.map (λ { (v , t , _) → v , t }) (M.right 17 x (fst (π'∘∙Hom 20 M.q) x)
                (cong (GroupStr._·_ (snd Z) _) (two _) ∙ GroupStr.·IdR (snd Z) _))

          module With (t : K.i (pt M.Y) ≡ pt F.fib) where
            module Ch = J.Chosen t using (module K; k; result)

            module D = DivisionRange.At.With 3 16 Ch.K.j (isConnectedSubtr 4 1 (K.covers (pt F.fib)))
              using (from-fibre)
            module P = Along 3 (π'-comm 18 {A = M.X}) (π'-comm 18 {A = F.fib})
              (π'∘∙Hom 19 Ch.k) (Higher.to-fibre₂₀ Ch.result) source using (reflect; target)
            module R = Along 3 (π'-comm 18 {A = F.fib}) (π'-comm 19 {A = S₊∙ 3})
              (compGroupHom (F.fib→A 19) (A.up 19)) projection P.target using (reflect)

            abstract
              detect : Reflects 3 (Ch.K.Q.A→B 19)
              detect = DivisibleExtension.reflect 3 (π'∘∙Hom 19 M.proj) (Ch.K.Q.A→B 19) (M.first 16)
                (λ x u v → P.reflect x u (assoc x ∙ v))
                where
                assoc : (x : π' 20 M.X) → fst (π'∘∙Hom 19 Ch.k) x ≡
                  fst (Ch.K.Q.A→B 19) (fst (π'∘∙Hom 19 M.proj) x)
                assoc = S.elim (λ _ → S.isSetPathImplicit) λ g → cong S.∣_∣₂ (∘∙-assoc Ch.K.j M.proj g)

              divide : Divisible 3 (π'Gr 20 F.fib)
              divide = D.from-fibre (K.full₂₀ (pt F.fib)) detect stage

              square : Divides 3 (F.A→B 20)
              square = FibreLiftingSquare.At.square 3 19 h divide
                (λ x u v → R.reflect x u (cong (fst (A.up 19)) v ∙ IsGroupHom.pres1 (snd (A.up 19))))

          abstract
            square : Divides 3 (F.A→B 20)
            square x y p = Tr.rec T.squash₁ (λ t → With.square t x y p)
              (fst (isConnectedPath 1 (isConnectedSubtr 2 1 K.simple) (K.i (pt M.Y)) (pt F.fib)))

      abstract
        square : Divides 3 (L.H h 20)
        square = By.compose 3 (A.down 20) (compGroupHom (F.A→B 20) (B.up 20))
          (By.equivalence 3 (GroupIso→GroupEquiv (invGroupIso (A.adj 20))))
          (By.compose 3 (F.A→B 20) (B.up 20)
            (λ x y p → T.rec2 T.squash₁ (λ m s → On.square m s x y p) models (C.section h))
            (By.equivalence 3 (GroupIso→GroupEquiv (B.adj 20))))

  open import Cubical.Foundations.HLevels using (isPropΠ)
  open import Cubical.Foundations.Equiv using (secEq)
  open import Cubical.Data.Nat using (ℕ; suc)
  open import Cubical.Data.Fin.Base using (fone)
  open import Cubical.Homotopy.Group.Base using (π'Gr; π'-comm)
  open import Cubical.Algebra.Group.Morphisms using (GroupEquiv; GroupHom)
  open import Cubical.Algebra.Group.MorphismProperties using (compGroupEquiv; invGroupEquiv; isSetGroupHom)
  open import ChosenCharts using (C)
  open import StemSeven.TorsionTransfer using (module Torsion)
  open import RelativeMultiple using (Killed)
  open import MultipleLift using (Divides)
  open import ThirdCubicLifting using (module L)
  open import ThirdCubicInvariant using (James; Agreement; chosen)
  open ThirdCubicTwentyOne using (W; Z; Projection)
  import BoundedKernel

  G = π'Gr 21 (S₊∙ 3)
  U = π'Gr 21 (S₊∙ 7)
  c = π'-comm 20 {A = S₊∙ 3}
  d = π'-comm 20 {A = S₊∙ 7}
  module Primary = Torsion G c 3 using (group)
  module Seven = Torsion U d 3 using (group)

  private
    Choice = S.∥ Σ[ h ∈ James ] Agreement h ∥₂
    read : Choice → GroupHom G U
    read = S.rec isSetGroupHom (λ { (h , _) → L.H h 20 })

  H : GroupHom G U
  H = read chosen

  module Given (low : Reduced 3 W) (two : Killed 2 Z)
    (projection : (h : James) → Agreement h → Projection h)
    (bound : T.∥ Σ[ k ∈ ℕ ] Killed (suc k) G ∥₁)
    (target : Reduced 3 U) (mark : GroupEquiv (C 3) Seven.group) where
    abstract
      square : Divides 3 H
      square = S.elim {B = λ s → Divides 3 (read s)}
        (λ _ → isProp→isSet (isPropΠ λ _ → isPropΠ λ _ → isPropΠ λ _ → T.squash₁))
        (λ { (h , a) → ThirdCubicTwentyOne.At.square h a low two (projection h a) }) chosen

      reduced : Reduced 3 G
      reduced = BoundedKernel.At.reduced 3 H square bound target

    private module A = Along 3 c d H square reduced using (equivalence)
    open A public using (equivalence)

    chart : GroupEquiv (C 3) Primary.group
    chart = compGroupEquiv mark (invGroupEquiv equivalence)

    generator = fst (fst (fst chart) fone)

    abstract
      orientation : fst H generator ≡ fst (fst (fst mark) fone)
      orientation = cong fst (secEq (fst equivalence) (fst (fst mark) fone))

open import Cubical.Foundations.Prelude using (refl)
open NineteenThirdComparison public using (G; c; H; module Primary; module Seven)
open import EighteenThirdTernary using (fifth-period; projection)
import FifteenCubicMark as Mark
import FifteenFifth as Five
import FifteenSeventh as Seventh
import NineteenThirdAway as Away

open NineteenThirdComparison.Given Five.reduced fifth-period projection
  Away.exponent Seventh.reduced Mark.seven public using
  (square; reduced; equivalence; chart; generator; orientation)

-- The Hopf image in π₂₂(S²) and suspension in π₂₃(S⁴) each span
-- a copy of C₃. All three charts are oriented by the degree-22 cubic
-- James invariant into the marked α₄ line on S⁷.
open import Cubical.Algebra.Group.Morphisms using (GroupEquiv)
open import ChosenCharts using (C)
open import StemSeven.TorsionTransfer using (inverse)
open import StemSeven.FourthStem using (q)
open import ThirteenLow using (module Hopf)
open import UnstableClient using (quaternionic)
open import SixteenFromFive using (exponent)

private module Low = HopfPrimaryTransfer.At 20 3
private module Line = Low.With (C 3) reduced chart using (module Complex; module Quaternionic)
module Two = Line.Complex (Hopf.chart 19)
module Four = Line.Quaternionic q (quaternionic 21) (λ _ _ → refl)
  2 (inverse 3 2 2 1 refl) exponent

twenty-two-two : GroupEquiv (C 3) Low.Two.group
twenty-two-two = Two.chart

twenty-two-three : GroupEquiv (C 3) Low.Primary.group
twenty-two-three = chart

twenty-three-four : GroupEquiv (C 3) Low.Four.group
twenty-three-four = Four.chart
