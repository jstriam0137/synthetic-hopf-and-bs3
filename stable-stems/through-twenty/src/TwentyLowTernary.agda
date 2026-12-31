{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality #-}
module TwentyLowTernary where

-- There is no 3-primary class in π₂₃(S³), hence none in
-- π₂₃(S²) or π₂₄(S⁴). The powers of two entering the two-letter
-- calculation come from the already marked lower charts.

open import Cubical.Foundations.Prelude
import Cubical.HITs.PropositionalTruncation as T

private module ThirdCubicTwentyTwo where
  -- The previous two groups of S⁵ have exponents two and four.
  -- The model comparison therefore makes the degree-22 cubic fibre
  -- 3-divisible. Both the fibre and twice the image in ΩS⁷ can be
  -- divided without any choice of lifts.

  open import Cubical.Foundations.Pointed

  private module ThirdCubicOdd where
    -- Degree 23 is odd in all three source summands. Thus the
    -- comparison of the cubic fibre with J₂(S²) extends one further
    -- step, without computing another divided power.

    open import Cubical.Foundations.Equiv using (fiber; isEquiv; isPropIsEquiv; compEquiv)
    open import Cubical.Foundations.Isomorphism using (iso; isoToIsEquiv)
    open import Cubical.Foundations.HLevels using (isOfHLevelRespectEquiv)
    open import Cubical.Functions.Embedding using (isEquiv→isEmbedding)
    import Cubical.HITs.SetTruncation as S
    open import Cubical.HITs.Sn.Base using (S₊∙)
    open import Cubical.Homotopy.Connected using (isConnectedSubtr)
    open import Cubical.Algebra.AbGroup.Base using (AbGroup; AbGroup→Group)
    open import CohomologyCoordinates using (module With)
    open import JamesLowDimension using (dim-stage₂)
    open import ThirdCubicInvariant using (James; Agreement; pairs)
    open import ThirdCubicExtension using (V; word; dimension)
    open import ThirdCubicFibre using (Over; connected; high)
    open import GeneratedRestriction using (module On)
    open import FibreCohomology using (Acyclic; fibre)
    open import LoopDetection using (Killed)
    import OddJames
    import ThirdCubicSources
    import ThirdCubicColumns
    import ThirdCubicFibre

    private
      module Last (A : AbGroup ℓ-zero) where
        module R = ThirdCubicSources.On A using (module At; module N; source)


        abstract
          trivial : isContr (R.source 23)
          trivial = isOfHLevelRespectEquiv 0
            (compEquiv (_ , R.At.P.pure 23 (subst (λ X → isContr S.∥ (V → typ X) ∥₂)
              (sym (With.sphere A 2 21)) (R.N.away 3 2 2 refl)))
              (_ , R.At.Z.first-only 23 (subst (λ X → isContr S.∥ (V → typ X) ∥₂)
              (sym (With.sphere A 4 19)) (R.N.away 3 0 4 refl))))
            (R.N.away 3 4 0 refl)

    module At (h : James) (a : Agreement h) (s : Over h) where
      module J = ThirdCubicFibre.At h a s using (module F; i; simple)

      abstract
        full : (v : typ J.F.fib) (A : AbGroup ℓ-zero) → Killed 3 (AbGroup→Group A) →
          Acyclic (fiber J.i v) A 21
        full v A k = T.rec (isPropIsEquiv _) (λ { (p , q) →
          fibre J.i J.simple A 21 (isEquiv→isEmbedding
            (On.restriction (word p) (fst h) refl J.i (isConnectedSubtr 6 1 high) connected
              dim-stage₂ dimension A 19 (ThirdCubicColumns.On.through-twenty-two p q h a A k ,
                isoToIsEquiv (iso (ThirdCubicColumns.On.C.column p q h a A k 23)
                  (λ _ → fst (Last.trivial A))
                  (λ _ → isContr→isProp (OddJames.On.three A 11) _ _) (snd (Last.trivial A)))))) v }) pairs

  open import Cubical.Data.Int.Base using (pos)
  open import Cubical.HITs.Sn using (S₊∙; sphereConnected)
  import Cubical.HITs.Truncation as Tr
  open import Cubical.Homotopy.Connected
  open import Cubical.Homotopy.Group.Base using (π'Gr; π'∘∙Hom; π'-comm)
  open import Cubical.Homotopy.Group.LES using (module π'LES)
  open import Cubical.Algebra.Group.Morphisms using (isInIm)
  open import Cubical.Algebra.Group.MorphismProperties using (GroupIso→GroupEquiv; invGroupIso)
  open import Cubical.Algebra.Group.ZAction using (_ℤ[_]·_; homPresℤ·)
  open import StemSeven.TorsionTransfer using (module Torsion; inverse)
  open import PrimaryVanishing using (Free)
  open import PrimaryHeight using (cancel)
  open import ThreeByThree using (send)
  open import RelativeMultiple using (Divisible; Killed)
  open import PeriodCharts using (times; along)
  open import ThirdCubicBridge using (Model; models; module ModelAt)
  open import ThirdCubicInvariant using (James; Agreement)
  open import ThirdCubicLifting using (module A; module B; V; W)
  import ThirdCubicFibre as C

  import DivisibleExtension
  import PrimeCofibreTransfer
  import PrimaryVanishing
  import DivisionRange
  import CoprimeComparison

  Low = π'Gr 20 (S₊∙ 5)
  High = π'Gr 21 (S₊∙ 5)
  Top = π'Gr 22 (S₊∙ 7)
  G = π'Gr 22 (S₊∙ 3)

  module At (low : Killed 2 Low) (high : Killed 4 High) (top : Killed 2 Top)
    (h : James) (a : Agreement h) where
    module F = π'LES h using (fib; fib→A; A→B; Ker-A→B⊂Im-fib→A)
    private
      module On (m : Model) (s : C.Over h) where
        module M = ModelAt m using (Y; compare; connected-q; first; onto; proj; q; right)
        module K = C.At h a s using (module Mark; covers; i; simple)
        module R = PrimeCofibreTransfer.On.Back 3 17 M.q
          (isConnectedSubtr 3 3 (sphereConnected 5)) M.connected-q M.compare 4
          (inverse 3 4 1 1 refl) (times {High} 3 4 high) using (reflect)

        abstract
          free : Free 3 (π'Gr 20 M.Y)
          free = PrimaryVanishing.At.along 3 (π'∘∙Hom 20 M.proj) (M.first 17)
            (λ x t → R.reflect x t (cancel {Low} 3 2 (inverse 3 2 2 1 refl) _
              (send {n = 3} (π'∘∙Hom 20 M.q) x t) (low _)))

          stage : Divisible 3 (π'Gr 21 M.Y)
          stage = DivisibleExtension.quotient 3 (π'∘∙Hom 21 M.proj) (M.onto 18) λ x →
            T.map (λ { (v , t , _) → v , t }) (M.right 18 x
              (pos 3 ℤ[ High ]· fst (π'∘∙Hom 21 M.q) x)
              (snd (inverse 4 3 3 2 refl) High _ (high _)))

        module With (t : K.i (pt M.Y) ≡ pt F.fib) where
          module Q = K.Mark (pt M.Y) t using (j)
          module D = DivisionRange.At.With 3 17 Q.j (isConnectedSubtr 4 1 (K.covers (pt F.fib)))
            using (from-fibre)
          abstract
            divide : Divisible 3 (π'Gr 21 F.fib)
            divide = D.from-fibre (ThirdCubicOdd.At.full h a s (pt F.fib)) (λ x r _ → free x r) stage

        abstract
          divide : Divisible 3 (π'Gr 21 F.fib)
          divide x = Tr.rec T.squash₁ (λ t → With.divide t x)
            (fst (isConnectedPath 1 (isConnectedSubtr 2 1 K.simple) (K.i (pt M.Y)) (pt F.fib)))

      Z = π'Gr 21 V
      c = π'-comm 20 {A = V}
      g = Torsion.scale Z c 3
      module Sat = CoprimeComparison.Along 3 c g using (saturated)

      abstract
        fibre : Divisible 3 (π'Gr 21 F.fib)
        fibre x = T.rec2 T.squash₁ (λ m s → On.divide m s x) models (C.section h)

        twice : (x : fst Z) → isInIm g (pos 2 ℤ[ Z ]· x)
        twice x = T.rec T.squash₁ (λ { (v , p) → T.map
          (λ { (w , t) → fst (F.fib→A 21) w , sym (homPresℤ· (F.fib→A 21) w (pos 3))
            ∙ cong (fst (F.fib→A 21)) t ∙ p }) (fibre v) })
          (F.Ker-A→B⊂Im-fib→A 21 _ (homPresℤ· (F.A→B 21) x (pos 2)
            ∙ along 2 (GroupIso→GroupEquiv (invGroupIso (B.adj 21))) top _))

        source : Divisible 3 Z
        source x = Sat.saturated 2 2 1 refl twice x T.∣ x , refl ∣₁

    abstract
      divide : Divisible 3 G
      divide = DivisionRange.along 3 (GroupIso→GroupEquiv (A.adj 21)) source

open import Cubical.Data.Int.Base using (pos)
open import Cubical.Data.Sigma using (≡-×)
open import Cubical.HITs.Sn.Base using (S₊∙)
import Cubical.HITs.SetTruncation as S
open import Cubical.Homotopy.Group.Base using (π'Gr)
open import Cubical.Algebra.Group.Morphisms using (GroupHom)
open import Cubical.Algebra.Group.MorphismProperties using (makeIsGroupHom)
open import Cubical.Algebra.Group.ZAction using (homPresℤ·)
open import UnstableClient using (quaternionic)
open import ThirteenLow using (module Hopf)
open import ChosenCharts using (C; _⊕_; K; P)
open import PeriodCharts using (along; both; period)
open import RelativeMultiple using (Divisible; Killed)
open ThirdCubicTwentyTwo using (G; Top; High; module At)
open import PrimaryVanishing using (Free)
open import EighteenThirdTernary using (fifth-period)
open import SixteenSelectedCharts using (twenty-three-seven)
open import SeventeenFifthMarked using (twenty-two-five)
open import SeventeenUnstableOdd using (module Three)
import PrimaryVanishing
import ThirdCubicInvariant
import ThirdSphereExponent
import BoundedDivision

private
  abstract
    high : Killed 4 High
    high = along 4 twenty-two-five (both {C 4} {K} 4 (period 3 1)
      (both {C 2} {C 2} 4 (period 1 2) (period 1 2)))

    top : Killed 2 Top
    top = along 2 twenty-three-seven (both {C 2} {P} 2 (period 1 1)
      (both {C 2} {K} 2 (period 1 1) (both {C 2} {C 2} 2 (period 1 1) (period 1 1))))

abstract
  divide : Divisible 3 G
  divide x = T.rec T.squash₁ (λ { (h , a) → At.divide fifth-period high top h a x })
    ThirdCubicInvariant.exists

  three : Free 3 G
  three x t = T.rec (S.squash₂ _ _) (λ { (d , k) → BoundedDivision.On.cancel 3 G divide d k x t })
    (ThirdSphereExponent.At.exponent 19)

  two : Free 3 (π'Gr 22 (S₊∙ 2))
  two = PrimaryVanishing.At.via 3 (Hopf.chart 20) three

private
  U = π'Gr 23 (S₊∙ 7)
  p : GroupHom (U ⊕ G) U
  p = fst , makeIsGroupHom λ _ _ → refl
  q : GroupHom (U ⊕ G) G
  q = snd , makeIsGroupHom λ _ _ → refl

abstract
  four : Free 3 (π'Gr 23 (S₊∙ 4))
  four = PrimaryVanishing.At.via 3 (quaternionic 22) λ x t → ≡-×
    (Three.seven (fst x) (sym (homPresℤ· p x (pos 3)) ∙ cong fst t))
    (three (snd x) (sym (homPresℤ· q x (pos 3)) ∙ cong snd t))
