{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module SeventeenThird where

-- Double suspension π₂₀(S³) → π₂₂(S⁵) has zero image modulo
-- three. In particular no extension or choice of chart on π₂₀(S³)
-- enters the comparison.

open import Cubical.Foundations.Prelude
import Cubical.HITs.PropositionalTruncation as T

private module SeventeenThirdDescent where
  -- Detection by H₃ and its fibre gives the full image of
  -- double suspension modulo three, without a chart for π₂₀(S³).

  open import Cubical.Relation.Nullary using (¬_)
  open import Cubical.Algebra.Group.Instances.IntMod using (ℤGroup/_)
  open import RelativeMultiple using (Killed)

  private module TernaryDivisibility where
    -- For a ternary quotient of rank one, divisibility of the image
    -- is tested on its kernel and one lift of a nonzero class.
    open import Cubical.Foundations.Equiv using (invEq; secEq)
    open import Cubical.Data.Nat using (ℕ)
    open import Cubical.Data.Int.Base using (pos)
    open import Cubical.Data.Unit using (tt)
    open import Cubical.Algebra.Group.Base using (Group₀; GroupStr)
    open import Cubical.Algebra.Group.Morphisms using (IsGroupHom; GroupHom; GroupEquiv; isInIm; isInKer)
    open import Cubical.Algebra.Group.MorphismProperties using (makeIsGroupHom)
    open import Cubical.Algebra.Group.ZAction using (_ℤ[_]·_; homPresℤ·; rUnitℤ·)
    open import Cubical.Algebra.Group.Properties using (module GroupTheory)
    open import StemSeven.TorsionTransfer using (Comm; module Torsion)
    open import StemSeven.Cyclic120 using (module Chart)
    open import StemThree.CyclicPower using (module Generated)
    open import StemThree.TwoPrimaryReadout using (multiply)
    open import ThreeByThree using (send; Period)
    import CyclicTests
    import ScalarDivision
    open IsGroupHom

    module At {G B H : Group₀} (f : GroupHom G B) (r : GroupHom G H)
      (c : Comm B) (d : Comm H) where
      module A = Torsion B c 3
      module D = ScalarDivision.At H d 3
      private
        module Three = CyclicTests.Test 2 (1 , tt) (1 , tt)
        module V = GroupStr (snd G)
        module U = GroupStr (snd B)
        module W = GroupStr (snd H)
        module K = GroupStr (snd A.group)
        i : GroupHom A.group B
        i = fst , makeIsGroupHom (λ _ _ → refl)

      module Given (e : GroupEquiv (ℤGroup/ 3) A.group) (bound : Killed 6 B)
        (w : fst B) (t : Period 3 B w) (nz : ¬ (w ≡ U.1g))
        (v : fst G) (q : fst f v ≡ w) (a : isInKer r v)
        (ker : (x : fst G) → isInKer f x → D.Has (fst r x)) where
        private
          u : fst A.group
          u = w , t
          test : ¬ (pos 1 ℤ[ A.group ]· u ≡ K.1g)
          test p = nz (cong fst (sym (K.·IdR u) ∙ p))
          chart : GroupEquiv (ℤGroup/ 3) A.group
          chart = Three.For.chart tt (Generated.hom A.group u 2 (Chart.period 2 A.group e u))
            test test (Chart.bound 2 A.group e)

          abstract
            span : (x : fst B) → Period 3 B x → Σ[ n ∈ ℕ ] pos n ℤ[ B ]· w ≡ x
            span x p = n , sym (homPresℤ· i u (pos n)) ∙ cong fst (secEq (fst chart) (x , p))
              where
              n : ℕ
              n = fst (invEq (fst chart) (x , p))

            reduce : (x : fst G) (n : ℕ) → pos n ℤ[ B ]· w ≡ fst f x → D.Has (fst r x)
            reduce x n p = subst D.Has
              (pres· (snd r) _ _ ∙ cong (fst r x W.·_) (presinv (snd r) _
                ∙ cong W.inv (homPresℤ· r v (pos n) ∙ cong (pos n ℤ[ H ]·_) a ∙ rUnitℤ· H (pos n))
                ∙ GroupTheory.inv1g H) ∙ W.·IdR _)
              (ker (x V.· V.inv (pos n ℤ[ G ]· v)) (pres· (snd f) _ _
                ∙ cong (fst f x U.·_) (presinv (snd f) _
                  ∙ cong U.inv (homPresℤ· f v (pos n) ∙ cong (pos n ℤ[ B ]·_) q ∙ p))
                ∙ U.·InvR _))

        abstract
          divide : (x : fst G) → D.Has (fst r x)
          divide x = D.drop 2 2 1 refl (fst r x) (subst D.Has (homPresℤ· r x (pos 2))
            (reduce _ (fst s) (snd s)))
            where
            s : Σ[ n ∈ ℕ ] pos n ℤ[ B ]· w ≡ fst f (pos 2 ℤ[ G ]· x)
            s = span _ (cong (pos 3 ℤ[ B ]·_) (homPresℤ· f x (pos 2))
              ∙ sym (multiply B _ 3 2) ∙ bound _)

  open import Cubical.Foundations.Pointed
  open import Cubical.Foundations.Isomorphism using (Iso)
  open import Cubical.HITs.Sn.Base using (S₊∙)
  import Cubical.HITs.SetTruncation as S
  open import Cubical.Homotopy.Group.Base using (π'Gr; π'-comm; 1π')
  open import Cubical.Homotopy.Group.LES using (module π'LES)
  open import Cubical.Algebra.Group.Morphisms using (IsGroupHom; GroupEquiv; isInIm; isInKer)
  open import ThreeByThree using (Period)
  open import ThirdCubicInvariant using (James)
  open import ThirdCubicLifting using (module A; module B; module L)
  open import ThirdCubicProjection using (U; c; module T₇)
  open import SeventeenSuspension using (read; module D; module Top; G; E²)

  open IsGroupHom
  open S using (∣_∣₂)

  module At (h : James) (chart : GroupEquiv (ℤGroup/ 3) T₇.group)
    (period : Killed 6 U) (g : S₊∙ 19 →∙ S₊∙ 9) (a : S₊∙ 10 →∙ S₊∙ 7)
    (hit : isInIm (L.H h 8) ∣ a ∣₂) where
    module F = π'LES h
    module P = Top g
    w = ∣ a ∘∙ P.h ∣₂

    module Given (t : Period 3 U w) (nz : ¬ (w ≡ 1π' 20))
      (kill : (x : fst P.Y) → isInKer P.post x)
      (ker : (v : fst (π'Gr 18 F.fib)) → D.Has (fst read (fst (F.fib→A 18) v))) where
      private
        module R = TernaryDivisibility.At (L.H h 18) E² c (π'-comm 20 {A = S₊∙ 5})

        abstract
          bottom : (x : fst G) → isInKer (L.H h 18) x → D.Has (fst E² x)
          bottom x q = T.rec T.squash₁ (λ { (v , e) → subst D.Has
            (cong (fst read) e ∙ cong (fst E²) (Iso.sec (fst (A.adj 18)) x)) (ker v) })
            (F.Ker-A→B⊂Im-fib→A 18 _ (sym (Iso.ret (fst (B.adj 18)) _)
              ∙ cong (fst (B.down 18)) q ∙ pres1 (snd (B.down 18))))

          from : (v : fst P.X) → fst (L.H h 8) v ≡ ∣ a ∣₂ → (x : fst G) → D.Has (fst E² x)
          from v q = R.Given.divide chart period w t nz (fst P.pre v)
            (L.Right.natural 18 8 g h v ∙ cong (S.map (_∘∙ P.h)) q) (P.killed kill v) bottom

      abstract
        divide : (x : fst G) → D.Has (fst E² x)
        divide x = T.rec T.squash₁ (λ { (v , q) → from v q x }) hit

private module SeventeenThirdKernel where
  -- The fibre of the cubic James map on ΩS³ contributes nothing
  -- modulo three after double suspension on π₂₀(S³).

  open import Cubical.Foundations.Pointed
  open import Cubical.HITs.Sn.Base using (S₊∙)
  import Cubical.HITs.SetTruncation as S
  open import Cubical.Homotopy.Group.Base using (π'; π'Gr; π'∘∙Hom; π'-comm)
  open import Cubical.Algebra.Group.MorphismProperties using (compGroupHom)
  open import PrimitiveDegree using (Primitive)
  open import SeventeenShuffle using (Small)
  import ModuloImage

  private module SeventeenCircleDivision where
    -- Work on the circle bundle over J₂(S²). The bottom sphere
    -- has primitive degree on its quotient S⁵, so an exponent-six
    -- bound suffices to account for every class modulo three.
    open import Cubical.Foundations.HLevels
    open import Cubical.Homotopy.Loopspace using (Ω)
    open import MultipleLift using (Divides; module By)
    open import RelativeMultiple using (Killed)
    open import ThirdCubicInvariant using (James)
    open import ThirdCubicBridge using (Bridge)
    open import SeventeenSuspension using (read; module D; module Bottom)
    import PrimitiveDegree

    R = π'Gr 4 (Ω (S₊∙ 3))

    module At (h : James) (e : Bridge h) (small : Small)
      (bound : Killed 6 (π'Gr 18 (S₊∙ 5))) where
      open Bridge e
      g = compGroupHom (π'∘∙Hom 4 k) (F.fib→A 4)
      f = compGroupHom (π'∘∙Hom 18 k) (compGroupHom (F.fib→A 18) read)
      private
        module V = By 3
        q₁₉ = π'∘∙Hom 18 q
        module AtBottom (u : S₊∙ 5 →∙ X) (p : Primitive R (fst g S.∣ u ∣₂)) where
          y : S₊∙ 5 →∙ Ω (S₊∙ 3)
          y = (fst , refl) ∘∙ (k ∘∙ u)
          l = π'∘∙Hom 18 u
          d = π'∘∙Hom 18 (q ∘∙ u)

          abstract
            unit : Primitive (π'Gr 4 (S₊∙ 5)) S.∣ q ∘∙ u ∣₂
            unit = PrimitiveDegree.Along.project g (π'∘∙Hom 4 q) (to-sphere 1) S.∣ u ∣₂ p

            leg : Divides 3 (compGroupHom l q₁₉)
            leg = V.identify d (compGroupHom l q₁₉)
              (S.elim (λ _ → S.isSetPathImplicit) λ v → cong S.∣_∣₂ (∘∙-assoc q u v))
              (PrimitiveDegree.Sphere.divide 0 (q ∘∙ u) 15 unit)

            agrees : (x : π' 19 (S₊∙ 5)) →
              fst read (fst (π'∘∙Hom 18 y) x) ≡ fst f (fst l x)
            agrees = S.elim (λ _ → S.isSetPathImplicit) λ v → cong (fst read) (cong S.∣_∣₂
              (∘∙-assoc (fst , refl) (k ∘∙ u) v ∙ cong ((fst , refl) ∘∙_) (∘∙-assoc k u v)))

            divide : (x : π' 19 X) → D.Has (fst f x)
            divide = ModuloImage.At.Split.divide 3 (π'-comm 20 {A = S₊∙ 5}) l q₁₉ (to-sphere 15) leg f
              2 2 1 refl bound (λ z → subst D.Has (agrees z) (Bottom.divides y small z))

      abstract
        divide : (α : fst R) → Primitive R α → (x : π' 19 X) → D.Has (fst f x)
        divide α p x = T.rec T.squash₁ (λ { (v , t) → at v t }) (onto α)
          where
          at : (v : π' 5 X) → fst g v ≡ α → D.Has (fst f x)
          at = S.elim (λ _ → isProp→isSet (isPropΠ λ _ → T.squash₁)) λ u r →
            AtBottom.divide u (subst (Primitive R) (sym r) p) x

  open import Cubical.Data.Int.Base using (pos)
  import Cubical.HITs.Truncation as Tr
  open import Cubical.Homotopy.Connected
  open import Cubical.Homotopy.Group.LES using (module π'LES)
  open import Cubical.Algebra.Group.ZAction using (_ℤ[_]·_; homPresℤ·)
  open import FibreCohomology using (down)
  open import LoopDetection using (Mod)
  open import RelativeMultiple using (Killed; Divisible)
  open import ThirdCubicInvariant using (James; Agreement)
  open import ThirdCubicBridge using (Bridge; Extended; Higher; Model; models; module ModelAt)
  open import PrimeTransfer using (Reduced; module Along)
  open import ThreeByThree using (send; Reflects)
  open import SeventeenSuspension using (read; module D)
  import ThirdCubicFibre as C
  module SphereStep = SeventeenCircleDivision
  import DivisibleExtension
  import MultipleDetection

  module From (low : Reduced 3 (π'Gr 17 (S₊∙ 5))) (small : Small)
    (bound : Killed 6 (π'Gr 18 (S₊∙ 5))) (α : fst SphereStep.R) (prime : Primitive SphereStep.R α)
    (h : James) (a : Agreement h) where
    module F = π'LES h
    r = compGroupHom (F.fib→A 18) read

    private
      module On (m : Model) (s : C.Over h) where
        module M = ModelAt m
        module J = M.Into h a s
        module K = J.J
        module At (t : K.i (pt M.Y) ≡ pt F.fib) where
          module Ch = J.Chosen t
          module Q = Ch.K.Q
          module O = ModuloImage.At.Exact 3 (π'-comm 20 {A = S₊∙ 5})
            (Q.A→B 18) (Q.B→fib 17) (Q.fib→A 17) (Q.A→B 17)
            (Q.Ker-B→fib⊂Im-A→B 17) (Q.Im-B→fib⊂Ker-fib→A 17)
            (Q.Ker-fib→A⊂Im-B→fib 17) (Q.Im-fib→A⊂Ker-A→B 17) r
          q = π'∘∙Hom 17 M.q
          module V = MultipleDetection.By.On 3 Q.fib (isConnectedSubtr 4 1 (K.covers (pt F.fib)))
          module B = SphereStep.At h (Extended.basic (Higher.extended Ch.result)) small bound

          abstract
            source : Reduced 3 (π'Gr 17 M.X)
            source x u = M.reflect 14 bound _ u (homPresℤ· q x (pos 3)
              ∙ low _ (cong (pos 3 ℤ[ π'Gr 17 (S₊∙ 5) ]·_) (sym (homPresℤ· q x (pos 3)))
                ∙ send {n = 3} q _ u))

            detect : Reflects 3 (Q.A→B 17)
            detect = DivisibleExtension.reflect 3 (π'∘∙Hom 17 M.proj) (Q.A→B 17) (M.first 14)
              (λ x u v → A.reflect x u (assoc x ∙ v))
              where
              module A = Along 3 (π'-comm 16 {A = M.X}) (π'-comm 16 {A = F.fib})
                (π'∘∙Hom 17 Ch.k) (Higher.to-fibre₁₈ Ch.result) source
              assoc : (x : π' 18 M.X) → fst (π'∘∙Hom 17 Ch.k) x ≡
                fst (Q.A→B 17) (fst (π'∘∙Hom 17 M.proj) x)
              assoc = S.elim (λ _ → S.isSetPathImplicit) λ g → cong S.∣_∣₂ (∘∙-assoc Ch.K.j M.proj g)

            divisible : Divisible 3 (π'Gr 17 Q.fib)
            divisible = V.L.At.divide 15 (V.vanishing 15 through)
              where
              through : Mod 3 Q.fib 18
              through A k = down A 18 (K.full (pt F.fib) A k)

            initial : (y : π' 19 M.Y) → D.Has (fst r (fst (Q.A→B 18) y))
            initial y = T.rec T.squash₁ (λ { (v , q) → subst D.Has
              (cong (fst r) (assoc v ∙ cong (fst (Q.A→B 18)) q)) (B.divide α prime v) }) (M.onto 15 y)
              where
              assoc : (x : π' 19 M.X) → fst (π'∘∙Hom 18 Ch.k) x ≡
                fst (Q.A→B 18) (fst (π'∘∙Hom 18 M.proj) x)
              assoc = S.elim (λ _ → S.isSetPathImplicit) λ g → cong S.∣_∣₂ (∘∙-assoc Ch.K.j M.proj g)

          divide : (x : π' 19 F.fib) → D.Has (fst r x)
          divide = O.divide initial divisible detect

        abstract
          divide : (x : π' 19 F.fib) → D.Has (fst r x)
          divide x = Tr.rec T.squash₁ (λ t → At.divide t x)
            (fst (isConnectedPath 1 (isConnectedSubtr 2 1 K.simple) (K.i (pt M.Y)) (pt F.fib)))

    abstract
      divide : (x : π' 19 F.fib) → D.Has (fst r x)
      divide x = T.rec2 T.squash₁ (λ m s → On.divide m s x) models (C.section h)

open import Cubical.Foundations.Pointed
open import Cubical.Foundations.HLevels
open import Cubical.Data.Nat using (ℕ)
open import Cubical.Data.Int.Base using (pos)
open import Cubical.HITs.Sn.Base using (S₊∙)
import Cubical.HITs.SetTruncation as S
open import Cubical.Homotopy.Group.Base using (π'; π'Gr; 1π')
open import StableStems.Third using (third-stem)
open import UnstableClient using (nine-three; nine-five; second-stem)
open import PrimeTransfer using (Reduced)
open import StemThree.TwoPrimaryReadout using (multiply)
open import ThreeByThree using (Period)
open import ChosenCharts using (C)
open import PeriodCharts using (along; period; both)
open import RelativeMultiple using (Killed)
open import ThirdCubicBridge using (Higher; through-nineteen)
open import ThirdCubicInvariant using (James; Agreement; exists)
open import ThirdCubicProductMap using (U)
open import ThirteenOctonionic using (twenty-seven)
open import ThirteenAlphaBeta using (low; low-three; post)
open import TenthSuspensions using (E₉)
open import OctonionicSquare using (module Tenth)
open import SeventeenSuspension public using (G; H; E²; module D)
import ThirdCubicProjection as P
import ThirdCubicLifting as Lift
import BetaOne as B
import BetaSeven
import FourteenFifthBounds as F
import ThirteenOddSpheres as Odd
import AlphaBetaSubgroup
import SixteenThird as Previous
import SeventeenBetaProduct as Companion
module Kernel = SeventeenThirdKernel
module Descent = SeventeenThirdDescent
open S using (∣_∣₂)

private
  module Basis = Previous.Basis

  abstract
    lower-bound : Reduced 3 U
    lower-bound x t = Odd.Five.odd 4 x (multiply U x 3 3 ∙ t)

    six : Killed 6 P.U
    six = along 6 twenty-seven (both {C 3} {C 2} 6 (period 2 2) (period 1 3))

  module At (h : James) (a : Agreement h) (e : Higher h) where
    module V = Lift.At (third-stem 0) nine-five nine-three (second-stem 3) (third-stem 2)
      ∣ B.α₁ 0 ∣₂ (B.three 0) (B.nonzero 0) h (Higher.extended e)
    module K = Kernel.From lower-bound Companion.small-image F.five Basis.α Basis.indivisible h a

    module On (b : S₊∙ 17 →∙ S₊∙ 7) (q : ∣ b ∣₂ ≡ BetaSeven.β₁) where
      module J = Companion.At b
      module L = Descent.At h Odd.Seven.chart six J.b₉ (B.α₁ 2)
        (V.lift-three ∣ B.α₁ 2 ∣₂ (B.three 2))
      abstract
        same : L.w ≡ low
        same = cong (fst post) (cong (fst E₉) (cong (fst Tenth.double) q))
        order : Period 3 (π'Gr 16 (S₊∙ 7)) ∣ b ∣₂
        order = subst (Period 3 (π'Gr 16 (S₊∙ 7))) (sym q) BetaSeven.three

        result : (x : fst G) → D.Has (fst E² x)
        result = L.Given.divide (subst (Period 3 P.U) (sym same) low-three)
          (λ z → AlphaBetaSubgroup.seven (sym same ∙ z)) (J.annihilates order) K.divide

    abstract
      divide : (x : fst G) → D.Has (fst E² x)
      divide x = choose BetaSeven.β₁ refl
        where
        choose : (z : π' 17 (S₊∙ 7)) → z ≡ BetaSeven.β₁ → D.Has (fst E² x)
        choose = S.elim (λ _ → isProp→isSet (isPropΠ λ _ → T.squash₁)) λ b q → On.result b q x

abstract
  divide : (x : fst G) → D.Has (fst E² x)
  divide x = T.rec T.squash₁ (λ { (h , a) → T.rec T.squash₁
    (λ e → At.divide h a e x) (through-nineteen h a) }) exists
