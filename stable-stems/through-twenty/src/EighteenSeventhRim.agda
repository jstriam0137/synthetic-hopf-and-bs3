{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality #-}
module EighteenSeventhRim where

-- The extra direction identified by the cubic James comparison
-- survives on S⁷. It is independent of every suspension from S⁶.

private module SeventhCubicLift where
  -- The third James invariant of a 3-primary class in π₂₅(S⁷)
  -- vanishes, and lifting it to the fibre costs at most one
  -- additional factor of three.
  open import Cubical.Foundations.Prelude hiding (lift)
  open import Cubical.Foundations.Isomorphism using (Iso)
  open import Cubical.HITs.Sn.Base using (S₊∙)
  import Cubical.HITs.PropositionalTruncation as T
  open import Cubical.Homotopy.Loopspace using (Ω)
  open import Cubical.Homotopy.Group.Base using (π'Gr)
  open import Cubical.Algebra.Group.Morphisms
  open import Cubical.Algebra.Group.MorphismProperties using
    (invGroupIso; GroupIso→GroupEquiv; compGroupEquiv; GroupIso→GroupHom)
  open import StemSeven.TorsionTransfer using (inverse)
  open import StemSeven.Cyclic120 using (module Chart)
  open import ThreeByThree using (send; Period)
  open import ChosenCharts using (C)
  open import PrimaryHeight using (cancel)
  open import MultipleLift using (Divides)
  open import SevenFibreHopf using (module Adj)
  open import SeventhCubicInvariant using (James; Agreement; exists)
  open import SeventhCubicFibre using (Over; module On)
  open import SixthRimBase using (module M)
  import TorsionLifts

  X = π'Gr 23 (Ω (S₊∙ 19))
  D = π'Gr 24 (Ω (S₊∙ 19))
  G = π'Gr 24 (S₊∙ 7)
  module V = M.InDegree 23 using (adj; realize)
  module Y = Adj (S₊∙ 18) using (adj)

  module Given (e : GroupEquiv (C 2) (π'Gr 24 (S₊∙ 19)))
    (e' : GroupEquiv (C 240) (π'Gr 25 (S₊∙ 19))) where
    private
      E = compGroupEquiv e (GroupIso→GroupEquiv (invGroupIso (Y.adj 23)))
      E' = compGroupEquiv e' (GroupIso→GroupEquiv (invGroupIso (Y.adj 24)))

      module By (h : James) (a : Agreement h) (s : Over h) (t : On.Base h a s) where
        module B = On.By h a s t

        j = B.Q.A→B 23
        r = B.F.fib→A 23
        g = B.F.A→B 23
        module Raise = TorsionLifts.Bound (B.F.B→fib 23) r (B.F.Ker-fib→A⊂Im-B→fib 23)
          27 3 80 (inverse 27 80 26 77 refl) (Chart.period 239 D E') using (raise)

        abstract
          first : (x : fst G) → Period 27 G x → TorsionLifts.Lift 81 r (Iso.inv (fst V.adj) x)
          first x per = Raise.raise y b (B.F.Ker-A→B⊂Im-fib→A 23 y
            (cancel {X} 27 2 (inverse 27 2 14 1 refl) _ (send {n = 27} g y b)
              (Chart.period 1 X E _)))
            where
            y : fst (π'Gr 23 (Ω (S₊∙ 7)))
            y = Iso.inv (fst V.adj) x
            b : Period 27 (π'Gr 23 (Ω (S₊∙ 7))) y
            b = send {n = 27} (GroupIso→GroupHom (invGroupIso V.adj)) x per

          second : (x : fst G) → Period 27 G x → TorsionLifts.Lift 81 V.realize x
          second x per = T.rec T.squash₁ (λ { (w , order , q) → T.map
            (λ { (y , b , u) → y , b , cong (Iso.fun (fst V.adj))
              (sym (B.same 23 y) ∙ cong (fst r) u ∙ q) ∙ Iso.sec (fst V.adj) x })
            (TorsionLifts.lift j 81 (TorsionLifts.combine j 9 9 sq sq) w order) }) (first x per)
            where
            sq : Divides 9 j
            sq = TorsionLifts.nine j (B.J.divides-full 20 3 refl)

    abstract
      lift : (x : fst G) → Period 27 G x → TorsionLifts.Lift 81 V.realize x
      lift x b = T.rec T.squash₁ (λ { (h , a) → T.rec T.squash₁
        (λ { (s , t) → By.second h a s t x b }) (On.marked h a) }) exists

private module SeventhRimSplit where
  -- The projection of a rim generator is a triple on S⁶. The
  -- correction to lifting 80σ over the degree-three map lies in
  -- π₂₄(S¹⁶), hence is killed by two. This gives a lift of order
  -- three without choosing a Toda nullhomotopy.

  open import Cubical.Foundations.Pointed
  open import Cubical.Data.Int.Base using (pos)
  open import Cubical.HITs.Sn.Base using (S₊∙)
  import Cubical.HITs.SetTruncation as S
  import Cubical.HITs.PropositionalTruncation as T
  open import Cubical.Homotopy.Group.SuspensionMap using (suspMapπ'Hom)
  open import Cubical.Algebra.Group.ZAction using (_ℤ[_]·_)
  open import RelativeMultiple using (Killed)
  import TorsionLifts

  private module RelativeDegreeLift where
    -- A suspended p-torsion class lifts with its order intact if
    -- the projection of the axis is a p-fold multiple and multiplication
    -- by p is invertible on the next sphere group. Pull back first to
    -- the fibre of degree p, where the order correction is elementary.
    open import Cubical.Foundations.Prelude hiding (lift; J)
    open import Cubical.Foundations.Equiv using (invEq; secEq)
    open import Cubical.Foundations.Isomorphism using (Iso; invIso; isoToEquiv)
    open import Cubical.Foundations.GroupoidLaws using (rUnit)
    open import Cubical.Foundations.HLevels using (isPropΠ)
    open import Cubical.Data.Nat using (ℕ; suc; +-zero)
    open import Cubical.Data.Sigma using (ΣPathP)
    open import Cubical.Homotopy.Loopspace using (Ω)
    open import Cubical.Homotopy.Group.Base using (π'; π'Gr; π'∘∙Hom; π'Iso)
    open import Cubical.Homotopy.Group.LES using (module π'LES)
    open import Cubical.Algebra.Group.Morphisms
    open import Cubical.Algebra.Group.MorphismProperties using
      (GroupIso→GroupHom; GroupIso→GroupEquiv; compGroupHom; compGroupEquiv; invGroupEquiv; GroupEquiv→GroupHom)
    open import HopfInvariantOne.Geometry.FiberSquareNaturality using (boundary; projection; module Square)
    open import HopfInvariantOne.Geometry.FiberSequence using (module FiberSequence)
    open import StemSeven.TorsionTransfer using (Inverse)
    open import HigherStems.ScalarComposition using (degree; source-degree; target-degree)
    open import ThreeByThree using (send; Period)
    import AdditiveAdjunction as A
    open S using (∣_∣₂)

    module Over {X Y : Pointed₀} (f : X →∙ Y) (n : ℕ) where
      module Q = π'LES f
      module D = π'LES (projection f)
      private
        module V = FiberSequence f using (fiber-loop-iso)
        β = boundary f
        e : Ω Y ≃∙ D.fib
        fst e = isoToEquiv (invIso V.fiber-loop-iso)
        snd e = ΣPathP (snd β , refl)

        over : projection (projection f) ∘∙ ≃∙map e ≡ β
        over = ΣPathP (refl , sym (rUnit (snd β)))

        post = compGroupEquiv (GroupIso→GroupEquiv (A.On.At.adj Y n)) (π'Iso n e)
        back = GroupEquiv→GroupHom (invGroupEquiv post)
      δ = compGroupHom (GroupIso→GroupHom (A.On.At.adj Y n)) (π'∘∙Hom n β)

      private
        abstract
          square : (y : π' (suc (suc n)) Y) →
            fst (D.fib→A n) (fst (fst post) y) ≡ fst δ y
          square = S.elim (λ _ → S.isSetPathImplicit) λ u → cong ∣_∣₂
            (sym (∘∙-assoc (fst , refl) (≃∙map e) (A.On.At.down Y n u))
              ∙ cong (_∘∙ A.On.At.down Y n u) over)

      abstract
        lift : (p : ℕ) (u : π' (suc n) Q.fib) →
          TorsionLifts.Lift p (D.fib→A n) u → TorsionLifts.Lift p δ u
        lift p u = T.map λ { (z , a , b) → fst back z , send {n = p} back z a ,
          sym (square (fst back z)) ∙ cong (fst (D.fib→A n)) (secEq (fst post) z) ∙ b }

    module At {U V : Pointed₀} (q : U →∙ V) (m n p : ℕ) (v : S₊∙ (suc (suc n)) →∙ U) where
      module D = π'LES q
      A₀ = S₊∙ (suc (suc n))
      A₁ = S₊∙ (suc n)
      E = suspMapπ'Hom {A = A₁} m
      g = π'∘∙Hom (suc m) v
      t = degree (suc n) p
      module R = π'LES t
      K = π'Gr (suc m) A₀
      H = π'Gr (suc n) V
      J = π'Gr (suc (suc m)) A₀

      private
        module By (b : A₀ →∙ V) (s : b ∘∙ t ≡ q ∘∙ v) where
          module L = Square t q v b s using (on-fiber; projection-square)
          h = π'∘∙Hom (suc m) L.on-fiber
          abstract
            square : (y : π' (suc (suc m)) R.fib) →
              fst (D.fib→A (suc m)) (fst h y) ≡ fst g (fst (R.fib→A (suc m)) y)
            square = S.elim (λ _ → S.isSetPathImplicit) λ a → cong ∣_∣₂
              (sym (∘∙-assoc (projection q) L.on-fiber a)
                ∙ cong (_∘∙ a) L.projection-square ∙ ∘∙-assoc v (projection t) a)

            transfer : (x : fst K) → TorsionLifts.Lift p (R.fib→A (suc m)) x →
              TorsionLifts.Lift p (D.fib→A (suc m)) (fst g x)
            transfer x = T.map λ { (z , a , e) → fst h z , send {n = p} h z a ,
              square z ∙ cong (fst g) e }

        abstract
          divide : T.∥ Σ[ b ∈ fst H ] pos p ℤ[ H ]· b ≡ ∣ q ∘∙ v ∣₂ ∥₁ →
            T.∥ Σ[ b ∈ (A₀ →∙ V) ] b ∘∙ t ≡ q ∘∙ v ∥₁
          divide = T.rec T.squash₁ λ { (b , e) → choose b e }
            where
            choose : (b : fst H) → pos p ℤ[ H ]· b ≡ ∣ q ∘∙ v ∣₂ →
              T.∥ Σ[ b ∈ (A₀ →∙ V) ] b ∘∙ t ≡ q ∘∙ v ∥₁
            choose = S.elim (λ _ → isProp→isSet (isPropΠ λ _ → T.squash₁)) λ b e →
              T.map (b ,_) (Iso.fun S.PathIdTrunc₀Iso (source-degree (suc n) p b ∙ e))

          kills : (x : fst K) → Period p K x → isInIm E x → isInKer (R.A→B (suc m)) x
          kills x a = T.rec (S.squash₂ _ _) λ { (y , t) → sym (cong (fst (R.A→B (suc m))) t)
            ∙ action y ∙ cong (pos p ℤ[ K ]·_) t ∙ a }
            where
            action : (y : π' (suc m) A₁) →
              fst (R.A→B (suc m)) (fst E y) ≡ pos p ℤ[ K ]· fst E y
            action = S.elim (λ _ → S.isSetPathImplicit) λ a → target-degree a p

      abstract
        lift : (k : ℕ) → Inverse p k → Killed k J →
          T.∥ Σ[ b ∈ fst H ] pos p ℤ[ H ]· b ≡ ∣ q ∘∙ v ∣₂ ∥₁ →
          (x : fst K) → Period p K x → isInIm E x →
          TorsionLifts.Lift p (D.fib→A (suc m)) (fst g x)
        lift k unit small hit x a e = T.rec T.squash₁ (λ { (b , s) →
          By.transfer b s x (subst (λ z → TorsionLifts.Lift z (R.fib→A (suc m)) x) (+-zero p)
            (L.raise x a (R.Ker-A→B⊂Im-fib→A (suc m) x (kills x a e)))) }) (divide hit)
          where
          module L = TorsionLifts.Bound (R.B→fib (suc m)) (R.fib→A (suc m))
            (R.Ker-fib→A⊂Im-B→fib (suc m)) p 1 k unit (subst (λ z → Killed z J) (sym (+-zero k)) small)

  open import Cubical.Foundations.Prelude hiding (lift)
  open import Cubical.Foundations.Equiv using (invEq; secEq; _≃_)
  open import Cubical.Homotopy.Group.Base using (π'Gr; π'∘∙Hom)
  open import Cubical.Algebra.Group.Morphisms using (IsGroupHom; isInIm; isInKer)
  open import HopfInvariantOne.Geometry.FiberSquareNaturality using (projection)
  open import StemSeven.TorsionTransfer using (inverse)
  open import StableStems.Range using (module Stem)
  open import ThreeByThree using (Period)
  open import SixthRimBase using (module M)
  open import SixthRimReadout using (K)
  open import SixthTernaryRim using (Axis; shift)
  open import SixthRimPrimitive using (G; E; i; module R)

  open IsGroupHom
  open S using (∣_∣₂)

  D = π'Gr 23 (S₊∙ 16)
  q = projection M.bottom
  p = M.Q.fib→A 15
  module L = RelativeDegreeLift.Over M.bottom 22 using (lift; δ)

  module Given
    (small : Killed 2 D)
    (period : (x : fst G) → isInKer E x → Period 3 G x)
    (divide : (x : fst G) → Period 3 G x → T.∥ Σ[ b ∈ fst G ] pos 3 ℤ[ G ]· b ≡ x ∥₁) where

    abstract
      projected : (v : Axis) → T.∥ Σ[ b ∈ fst G ] pos 3 ℤ[ G ]· b ≡ ∣ q ∘∙ v ∣₂ ∥₁
      projected v = divide _ (period x (sym (R.realize-bottom x)
        ∙ cong (fst R.realize) (M.Q.Im-fib→A⊂Ker-A→B 15 _ T.∣ ∣ v ∣₂ , refl ∣₁)
        ∙ pres1 (snd R.realize)))
        where
        x : fst G
        x = fst p ∣ v ∣₂

      lift : (v : Axis) (z : fst K) → Period 3 K z → TorsionLifts.Lift 3 L.δ (fst (π'∘∙Hom 22 v) z)
      lift v z a = L.lift 3 _ (RelativeDegreeLift.At.lift q 21 14 3 v
        2 (inverse 3 2 2 1 refl) small (projected v) z a
        T.∣ invEq e z , secEq e z ∣₁)
        where
        e : fst (π'Gr 21 (S₊∙ 15)) ≃ fst K
        e = fst (Stem.step 7 6)

open import Cubical.Foundations.Prelude hiding (lift)
open import Cubical.Relation.Nullary using (¬_)
open import Cubical.Homotopy.Group.Base using (π'∘∙Hom)
open import Cubical.Algebra.Group.Morphisms using (isInIm)
open import ChosenCharts using (C; _⊕_; module All)
open import RimProjection using (complete)
open import UnstableClient using (fourth-stem; fifth-stem)
open import MarkedSeventh using (seventh-stem)
open import PeriodCharts using (along; period; both)
open import RelativeMultiple using (Killed)
open import SixthRimBase using (module M)
open import SixthStageGenerator using (Axis; Marked; Primitive; δ; K; G)
open import EighteenSeventhDescent using (Mark; value; indivisible)
open import EighteenSeventhAxes using (lower-six)
open import SixthTernaryRim using (J₂)
open import SeventhRimObstruction using (E₆; r)
import SixthRimPrimitive as Bottom
import SeventhRimObstruction as Test
import JamesInvariant

private
  module A = All complete using (seventeen-seven; sixteen-six)
  module L = JamesInvariant.Loop.On M.bottom using (module At; natural)
  module Hi = L.At 22 using (exact; exact-next; killed)
  module Lo = L.At 15 using (zero; δ)

  abstract
    small : Killed 24 Bottom.B
    small = along 24 A.seventeen-seven (both {C 8} {C 2 ⊕ C 3} 24 (period 7 3)
      (both {C 2} {C 3} 24 (period 1 12) (period 2 8)))

  module Det = Test.Given δ Lo.δ L.natural Lo.zero Hi.killed Hi.exact-next
    (fourth-stem 5) (fifth-stem 4) A.sixteen-six small (seventh-stem 7) lower-six
    using (outside; outside-scaled)

abstract
  detected : (v : Axis) → Marked v → (w : fst K) → Primitive w →
    (x : fst J₂) → fst δ x ≡ fst (π'∘∙Hom 22 v) w → ¬ isInIm E₆ (fst r x)
  detected = Det.outside

  outside : (m : Mark) → ¬ isInIm E₆ (value m)
  outside (v , t , x , e) = detected v t _ indivisible x e

open import Cubical.Data.Int.Base using (pos)
open import Cubical.Algebra.Group.ZAction using (_ℤ[_]·_)
open import StemSeven.TorsionTransfer using (inverse)
open import MarkedSixth using (sixth-stem)
open import ThreeByThree using (Period)

import TorsionLifts

axis : Mark → fst G
axis m = pos 32 ℤ[ G ]· value m

abstract
  separate : (m : Mark) → ¬ isInIm E₆ (axis m)
  separate (v , t , x , e) = Det.outside-scaled 32 (inverse 3 32 2 21 refl) v t _ indivisible x e

  lift : (x : fst G) → Period 27 G x → TorsionLifts.Lift 81 r x
  lift = SeventhCubicLift.Given.lift (sixth-stem 11) (seventh-stem 10)

open import Cubical.HITs.PropositionalTruncation as T using (∥_∥₁)
open import Cubical.Algebra.Group.Base using (GroupStr)
open import Cubical.Algebra.Group.Morphisms using (GroupHom; isInKer; GroupEquiv)
open import Cubical.Algebra.Group.MorphismProperties using (makeIsGroupHom)
open import Cubical.Algebra.Group.Subgroup using (kerGroup)
open import Cubical.Algebra.Group.ZAction using (homPresℤ·)
open import StemSeven.Cyclic120 using (module Chart)
open import StemSeven.TorsionTransfer using (module Torsion)
open import StemThree.TwoPrimaryReadout using (multiply)
open import ThreeByThree using (send)
open import SixthTripleDivision using (sixth)
open import SixthStageBottom using (X)
open import EighthClassification using (eighth-stem)
open import EighteenSeventhAxes using (bottom) renaming (axis to covers)
open import EighteenSeventhDescent using (α; σ)
open import SeventhRimChart using (Choice; module Primary; module With)
open import PrimeTransfer using (Reduced)

import SeventhRimExtension
import TenthComplete

private
  include : GroupHom (kerGroup Bottom.E) Bottom.G
  include = fst , makeIsGroupHom (λ _ _ → refl)

  abstract
    two : Killed 2 SeventhRimSplit.D
    two = along 2 (eighth-stem 6) (both {C 2} {C 2} 2 (period 1 1) (period 1 1))

    bound : (w : fst Bottom.G) → isInKer Bottom.E w → Period 3 Bottom.G w
    bound w t = sym (homPresℤ· include (w , t) (pos 3))
      ∙ cong fst (Chart.period 2 _ TenthComplete.Lower.kernel-chart (w , t))

    split : (v : Axis) → TorsionLifts.Lift 3 δ (fst (π'∘∙Hom 22 v) α)
    split v = SeventhRimSplit.Given.lift two bound sixth v α
      (sym (multiply K σ 3 80) ∙ Chart.period 239 K (seventh-stem 7) σ)

module Given (five : Killed 24 X) where
  private module U = SeventhRimExtension.Given δ Hi.exact bottom five (seventh-stem 7) lift

  abstract
    choice : ∥ Choice ∥₁
    choice = T.rec T.squash₁ (λ { (v , t) → T.map
      (λ { (x , b , e) → record
        { a = axis (v , t , x , e)
        ; order = send {n = 3} (Torsion.scale G SeventhRimExtension.c 32) _
            (send {n = 3} r x b)
        ; separate = separate (v , t , x , e)
        ; cover = U.At.generates v t x e
        } }) (split v) }) covers

    reduced : Reduced 3 G
    reduced x t = T.rec (Cubical.Algebra.Group.Base.GroupStr.is-set (snd G) _ _)
      (λ a → With.reduced a x t) choice

    one : GroupEquiv (C 3) SeventhRimExtension.B.group →
      (u : fst X) → Period 3 X u → ¬ (u ≡ Cubical.Homotopy.Group.Base.1π' 23) →
      isInKer SeventhRimExtension.E² u → ∥ GroupEquiv (C 3) Primary.group ∥₁
    one e u p nz z = T.map (λ a → With.Via.one a e u p nz z) choice

    two-lines : GroupEquiv (C 3) SeventhRimExtension.B.group →
      (u : fst X) → Period 3 X u → ¬ isInKer SeventhRimExtension.E² u →
      ∥ GroupEquiv (C 3 ⊕ C 3) Primary.group ∥₁
    two-lines e u p nz = T.map (λ a → With.Via.two a e u p nz) choice
