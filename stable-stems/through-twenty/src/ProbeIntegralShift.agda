{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}

module ProbeIntegralShift where

-- Changing the lifting through the integral fibre changes precisely
-- the last fourth-stage observation. All lower readings remain fixed.

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Data.Unit using (tt)
open import HopfInvariantOne.Geometry.ProductCohomologyRange using (Product∙)

private module Translation where
  -- The chosen integral coordinate acts simultaneously on every
  -- lifting of a probe. Row evaluation reduces to the two axes.

  private module TruncatedFibreAction where
    -- A class supported on a truncated fibre acts on the total space
    -- through the stable wedge-to-product comparison. The extension
    -- takes place over the base and hence keeps that projection fixed.
    open import Cubical.Foundations.HLevels
    open import Cubical.Foundations.Isomorphism using (Iso)
    open import Cubical.Data.Nat using (ℕ; suc; _+_)
    open import Cubical.Data.Nat.Order using (_≤_)
    open import Cubical.HITs.Wedge.Base using (_⋁∙ₗ_; ⋁↪)
    open import Cubical.HITs.Pushout.Base using (inl; inr; push)
    open import Cubical.Homotopy.Connected using (isConnected; isConnectedFun≤; module elim)
    open import Cubical.Homotopy.BlakersMassey using (isConnected⋁↪)

    module On {X Y Z : Pointed₀} (p : Y →∙ X) (F : typ X → Type)
        (to : (y : typ Y) → F (fst p y))
        (pack : (x : typ X) → F x → typ Y)
        (ret : (y : typ Y) → pack (fst p y) (to y) ≡ y)
        (axis : Z →∙ (F (fst p (pt Y)) , to (pt Y)))
        (n m d : ℕ) (cy : isConnected (2 + n) (typ Y)) (cz : isConnected (2 + m) (typ Z))
        (level : (x : typ X) → isOfHLevel d (F x)) (bound : d ≤ suc m + suc n) where
      R = Product∙ Y Z
      private
        W = Y ⋁∙ₗ Z
        i : typ W → typ R
        i = ⋁↪ {A = Y} {B = Z}
        T : typ R → TypeOfHLevel ℓ-zero d
        T s = F (fst p (fst s)) , level (fst p (fst s))
        section : (w : typ W) → fst (T (i w))
        section (inl y) = to y
        section (inr z) = fst axis z
        section (push tt j) = snd axis (~ j)

        iso = elim.isIsoPrecompose i d T (isConnectedFun≤ d (suc m + suc n) i bound (isConnected⋁↪ cy cz))

      abstract
        extended : (s : typ R) → F (fst p (fst s))
        extended = Iso.inv iso section

        left : (y : typ Y) → extended (y , pt Z) ≡ to y
        left y = funExt⁻ (Iso.sec iso section) (inl y)

        right : (z : typ Z) → extended (pt Y , z) ≡ fst axis z
        right z = funExt⁻ (Iso.sec iso section) (inr z)

      action : R →∙ Y
      action = (λ s → pack (fst p (fst s)) (extended s)) ,
        cong (pack (fst p (pt Y))) (left (pt Y)) ∙ ret (pt Y)

      abstract
        first : (y : typ Y) → fst action (y , pt Z) ≡ y
        first y = cong (pack (fst p y)) (left y) ∙ ret y
        second : (z : typ Z) → fst action (pt Y , z) ≡ pack (fst p (pt Y)) (fst axis z)
        second z = cong (pack (fst p (pt Y))) (right z)

  open import Cubical.Data.Nat using (ℕ; _+_)
  open import Cubical.Data.Nat.Order using (_≤_)
  open import Cubical.Algebra.AbGroup.Base
  open import Cubical.Algebra.AbGroup.Instances.IntMod using (ℤ/2)
  open import Cubical.Algebra.Group.Morphisms using (IsGroupHom)
  open import Cubical.HITs.SetTruncation using (∣_∣₂)
  import Cubical.HITs.PropositionalTruncation as T
  open import Cubical.Cohomology.EilenbergMacLane.Base using (coHomHom∙; coHomFun∙)
  open import AdamsTerms using (H; module At)
  open import SuspendedProjectiveClass using (K)
  open IsGroupHom

  open import Cubical.Foundations.HLevels
  open import Cubical.Data.Fin.Base using (Fin)
  open import Cubical.HITs.Truncation using (isOfHLevelTrunc)
  open import Cubical.Homotopy.Connected using (isConnected)
  open import Cubical.Homotopy.EilenbergMacLane.Base using (hLevelEM)
  open import Cubical.ZCohomology.Properties using (isConnectedKn)
  open import HopfInvariantOne.Geometry.FiniteEMTower using (Observations; EMCoordinates)
  open import HopfInvariantOne.Geometry.CofiberCohomologyExact using (module Functor)
  open import StableProfiles using (P3)
  open import TwentyRelativeDomain using (P; coordinates; module I)
  import ProbeCoefficientAxis as Axis

  import StablePrimitiveClass as Primitive

  private
    abstract
      factors : (i : Fin 10) → isOfHLevel 66 (typ (K (EMCoordinates.degree (coordinates P) i)))
      factors (0 , _) = isOfHLevelPlus 18 (hLevelEM ℤ/2 46)
      factors (1 , _) = isOfHLevelPlus 15 (hLevelEM ℤ/2 49)
      factors (2 , _) = isOfHLevelPlus 11 (hLevelEM ℤ/2 53)
      factors (3 , _) = isOfHLevelPlus 10 (hLevelEM ℤ/2 54)
      factors (4 , _) = isOfHLevelPlus 9 (hLevelEM ℤ/2 55)
      factors (5 , _) = isOfHLevelPlus 1 (hLevelEM ℤ/2 63)
      factors (6 , _) = isOfHLevelPlus 3 (hLevelEM ℤ/2 61)
      factors (7 , _) = isOfHLevelPlus 1 (hLevelEM ℤ/2 63)
      factors (8 , _) = isOfHLevelPlus 0 (hLevelEM ℤ/2 64)
      factors (9 , _) = isOfHLevelPlus 0 (hLevelEM ℤ/2 64)

      on-layer : isOfHLevel 66 (typ Axis.L)
      on-layer = isOfHLevelΠ 66 factors

  module On (X : Pointed₀) (o : Observations X (coordinates P3)) where
    module A = Axis.Over X o
    module C = A.C
    Y = C.next
    base : Y →∙ X
    base = (λ y → fst (fst y)) , refl
    private
      to : (y : typ Y) → A.F (fst base y)
      to y = snd (fst y) , snd y
      pack : (x : typ X) → A.F x → typ Y
      pack x z = (x , fst z) , snd z
      abstract
        level : (x : typ X) → isOfHLevel 65 (A.F x)
        level x = isOfHLevelΣ 65 (isOfHLevelTrunc 65)
          (λ z → isOfHLevelPath' 65 on-layer (fst A.q (x , z)) _)

    module With (cy : isConnected 43 (typ Y)) where
      module Act = TruncatedFibreAction.On {X = X} {Y = Y} {Z = I.Z}
        base A.F to pack (λ _ → refl) A.axis-at 41 62 65 cy (isConnectedKn 62) level (40 , refl)
        using (action; first; second)
      abstract
        translate : {U : Pointed₀} → (U →∙ Y) → (U →∙ I.Z) → U →∙ Y
        translate f g = Act.action ∘∙ ((λ x → fst f x , fst g x) , λ i → snd f i , snd g i)

        evaluates : {U : Pointed₀} (f : U →∙ Y) (g : U →∙ I.Z) (u : typ U) →
          fst Act.action (fst f u , fst g u) ≡ fst (translate f g) u
        evaluates f g u = refl

        stays : (y : typ Y) (z : typ I.Z) → fst base (fst Act.action (y , z)) ≡ fst base y
        stays y z = refl

        fixed : {U : Pointed₀} (f : U →∙ Y) (g : U →∙ I.Z) →
          fst (base ∘∙ translate f g) ≡ fst (base ∘∙ f)
        fixed f g = refl

        effect : {U : Pointed₀} (f : U →∙ Y) (g : U →∙ I.Z) (d : ℕ)
          (h : 2 + d ≤ 105) (u : fst (H Y d)) →
          coHomFun∙ d (translate f g) u ≡ AbGroupStr._+_ (snd (H U d))
            (coHomFun∙ d f u) (coHomFun∙ d g (coHomFun∙ d A.integral u))
        effect {U} f g d h u = sym (N.compose pair Act.action u)
          ∙ cong (coHomFun∙ d pair) (S.combine (coHomFun∙ d Act.action u) u (coHomFun∙ d A.integral u)
            (N.compose S.l Act.action u ∙ N.homotopy (Act.action ∘∙ S.l) (idfun∙ Y) Act.first u ∙ N.identity Y u)
            (N.compose S.r Act.action u ∙ N.homotopy (Act.action ∘∙ S.r) A.integral Act.second u))
          ∙ pres· (snd (coHomHom∙ d pair)) (coHomFun∙ d S.p u) (coHomFun∙ d S.q (coHomFun∙ d A.integral u))
          ∙ cong₂ V._+_ (N.compose pair S.p u ∙ N.homotopy (S.p ∘∙ pair) f (λ _ → refl) u)
            (N.compose pair S.q (coHomFun∙ d A.integral u)
             ∙ N.homotopy (S.q ∘∙ pair) g (λ _ → refl) (coHomFun∙ d A.integral u))
          where
          pair : U →∙ Product∙ Y I.Z
          pair = (λ x → fst f x , fst g x) , λ i → snd f i , snd g i
          module N = Functor ℤ/2 d
          module V = AbGroupStr (snd (H U d))
          module S = Primitive.Split ℤ/2 d 41 62 {A = Y} {B = I.Z} cy (isConnectedKn 62) h

private module IntegralColumn where
  -- The additional integral coordinate has a one-letter contribution
  -- to the last row, the first square of its degree-63 observation.
  open import Cubical.Foundations.Pointed.Homogeneous using (→∙Homogeneous≡)
  open import Cubical.Data.Bool using (true)
  open import Cubical.Data.Nat using (ℕ; suc; _+_)
  open import Cubical.Data.Nat.Order using (_<_)
  open import Cubical.Data.List.Base using ([]; _∷_)
  open import Cubical.Algebra.AbGroup.Instances.IntMod using (ℤ/2)
  open import Cubical.Algebra.Group.Morphisms using (IsGroupHom)
  open import Cubical.HITs.SetTruncation using (∣_∣₂)
  import Cubical.HITs.SetTruncation as ST
  import Cubical.HITs.PropositionalTruncation as T
  open import Cubical.Cohomology.EilenbergMacLane.Base using (coHomFun∙; 0ₕ∙)
  open import Cubical.Homotopy.EilenbergMacLane.Properties using (isConnectedEM; isHomogeneousEM)
  open import HopfInvariantOne.Geometry.SteenrodConnecting using (SqRed⁺; SqRed⁺-natural)
  open import AdamsTerms using (H; module At)
  open import SuspendedProjectiveClass using (K)
  open IsGroupHom

  open import Cubical.Data.Bool using (true≢false)
  open import Cubical.Relation.Nullary using (¬_)
  open import Cubical.Data.Nat.Order using (<-+ˡ)
  open import Cubical.Data.Nat using (+-suc)
  open import Cubical.Homotopy.Connected using (isConnected; isConnectedSubtr)
  open import Cubical.Homotopy.EilenbergMacLane.Base using (hLevelEM)
  import Cubical.HITs.Truncation as Tr
  open import HopfInvariantOne.Geometry.FiniteEMTower using (evaluation)
  open import SteenrodChains using (shift; Chain; _#_)
  open import TwentyRelativeDomain using (P; R)
  open import TwentyRelativeColumn using (module E)
  open import SteenrodCoefficient using (module Window)
  import RestrictRow
  import ProbeEquationReadings

  Y = K 63
  axis : (i : E.Idx) → Y →∙ E.factors i
  axis (5 , _) = idfun∙ Y
  axis _ = const∙ _ _

  entry : Y →∙ E.L
  entry = evaluation {L = E.coordinates} axis

  private
    module A = At Y using (module R)
    module F = At.R E.L using (faithful; square)
    module W = Window 62 1
    module Row = RestrictRow.AtLayer P 41 21 using (module On)
    tail : Chain → Chain
    tail [] = []
    tail (a ∷ l) = l

    abstract
      bottom : (n : ℕ) → n < 63 → (x : fst (H Y n)) → x ≡ 0ₕ∙ n
      bottom n (m , p) = ST.elim (λ _ → ST.isSetPathImplicit) λ u →
        cong ∣_∣₂ (→∙Homogeneous≡ (isHomogeneousEM n) (funExt λ y →
          cong (Tr.rec (hLevelEM ℤ/2 n) (fst u))
             (isContr→isProp h Tr.∣ y ∣ₕ Tr.∣ pt Y ∣ₕ) ∙ snd u))
        where
        h : isConnected (2 + n) (typ Y)
        h = isConnectedSubtr (2 + n) m
          (subst (λ d → isConnected d (typ Y)) (sym (+-suc m (suc n)) ∙ refl)
            (subst (λ d → isConnected (suc d) (typ Y)) (sym p) (isConnectedEM 63)))

      low : (i : ℕ) → shift P i < 20 → (x : fst (H Y (43 + shift P i))) → x ≡ 0ₕ∙ _
      low i b = bottom (43 + shift P i) (<-+ˡ {k = 43} b)

      only : coHomFun∙ 63 entry (E.fundamental 5) ≡ W.u
      only = cong (coHomFun∙ 63 entry) (E.reads (5 , tt))
        ∙ cong ∣_∣₂ (→∙Homogeneous≡ (isHomogeneousEM 63) refl)

      letter : E.term 21 (5 # (1 ∷ [])) ≡ SqRed⁺ 63 1 (E.fundamental 5)
      letter = F.faithful 64 _ _ (E.C.actual 21 (5 # (1 ∷ [])) refl
        ∙ sym (F.square 63 1 (E.fundamental 5)))

  abstract
    formula : coHomFun∙ 64 entry (E.expression 21 (R 5)) ≡ SqRed⁺ 63 1 W.u
    formula = Row.On.leading 20 (1 , refl) {Y} low entry (5 # (1 ∷ [])) (tail (R 5)) tt
      ∙ cong (coHomFun∙ 64 entry) letter ∙ SqRed⁺-natural 63 1 entry (E.fundamental 5)
      ∙ cong (SqRed⁺ 63 1) only

    marked : W.Basis.Extend → ¬ (coHomFun∙ 64 entry (E.expression 21 (R 5)) ≡ 0ₕ∙ 64)
    marked ext p = true≢false
      (sym (D.reads 2 (1 ∷ []) (SqRed⁺ 63 1 W.u) (A.R.word-agrees 63 (1 ∷ []) W.u) tt)
        ∙ cong (fst D.χ) (sym formula ∙ p) ∙ pres1 (snd D.χ))
      where module D = ProbeEquationReadings.Selector 62 1 ext (λ _ → true)

open import Cubical.Foundations.Pointed.Homogeneous using (→∙Homogeneous≡)
open import Cubical.Data.Bool using (false)
open import Cubical.Data.Nat using (ℕ; suc; _+_)
open import Cubical.Data.Nat.Order using (_<_)
open import Cubical.Algebra.AbGroup.Base
open import Cubical.Algebra.AbGroup.Instances.IntMod using (ℤ/2)
open import Cubical.Algebra.Group.Morphisms using (IsGroupHom)
open import Cubical.HITs.SetTruncation using (∣_∣₂)
import Cubical.HITs.SetTruncation as ST
import Cubical.HITs.PropositionalTruncation as T
open import Cubical.Cohomology.EilenbergMacLane.Base using (coHomHom∙; coHomFun∙; 0ₕ∙)
open import Cubical.Homotopy.EilenbergMacLane.Properties using (isConnectedEM; isHomogeneousEM)
open import AdamsTerms using (H; module At)
open import SuspendedProjectiveClass using (K)
open IsGroupHom

open import Cubical.Homotopy.Connected using (isConnected; isConnectedSubtr)
open import Cubical.Data.Nat.Order using (≤-trans)
import Cubical.Data.Nat
open import Cubical.Homotopy.EilenbergMacLane.Base using (hLevelEM)
open import Cubical.ZCohomology.Properties using (isConnectedKn)
import Cubical.HITs.Truncation as Tr
open import HopfInvariantOne.Geometry.CofiberCohomologyExact using (module Functor)
open import StableProfiles using (P3; P2; R3)
open import AdamsStage using (Spots; module State)
open import TwentyRelativeDomain using (module I)
open import TwentyRelativeEvaluation using (module L)
import ProbeCoefficientAxis as Axis
import TwentyRelativeStage as Stage
import SingleEMBasis
import FiberBoundaryNaturality as Natural
import StableFiberCohomology as Exact

private
  abstract
    gap : (d : ℕ) → d < 63 → (x : fst (H I.Z d)) → x ≡ 0ₕ∙ d
    gap d (m , p) = ST.elim (λ _ → ST.isSetPathImplicit) λ u →
      cong ∣_∣₂ (→∙Homogeneous≡ (isHomogeneousEM d) (funExt λ y →
        cong (Tr.rec (hLevelEM ℤ/2 d) (fst u))
           (isContr→isProp h Tr.∣ y ∣ₕ Tr.∣ pt I.Z ∣ₕ) ∙ snd u))
      where
      h : isConnected (2 + d) (typ I.Z)
      h = isConnectedSubtr (2 + d) m
        (subst (λ z → isConnected z (typ I.Z)) (sym (Cubical.Data.Nat.+-suc m (suc d)))
          (subst (λ z → isConnected (suc z) (typ I.Z)) (sym p) (isConnectedKn 62)))

module Over (X : Pointed₀) (o : Spots P3 42 X)
    (ready : State.Ready P3 42 X o 32)
    (presented : State.From.Presented P3 42 X o P2 R3 32) where
  module A = Axis.Over X o using (module C; α; φ; b; integral; q)
  module C = A.C
  module S = Stage.At false X o ready presented using (Realization; module W)
  module Shift = Translation.On.With X o S.W.E.connected using (translate; fixed; effect)
  Y = C.next
  base = Translation.On.base X o
  open Shift public using (translate; fixed)

  private
    c₁ : isConnected 43 (typ I.Z)
    c₁ = isConnectedSubtr 43 21 (isConnectedKn 62)
    c₂ : isConnected 44 (typ (K 63))
    c₂ = isConnectedSubtr 44 20 (isConnectedEM 63)
    module V = Exact.At.Range 41 I.s c₁ c₂ ℤ/2 63 (20 , refl) using (δ)
    module D = Natural.Along.For.Degree.Range I.s A.q A.b Axis.entry A.α A.φ (λ z → refl)
      ℤ/2 63 41 41 c₁ c₂ (isConnectedSubtr 43 1 (C.connected (fst ready))) L.connected
      (20 , refl) (20 , refl) using (natural)
    module N = Functor ℤ/2 63 using (compose; homotopy)

  abstract
    preserves : {U : Pointed₀} (f : U →∙ Y) (g : U →∙ I.Z) (d : ℕ) →
      d < 63 → (u : fst (H Y d)) → coHomFun∙ d (translate f g) u ≡ coHomFun∙ d f u
    preserves {U} f g d p u = Shift.effect f g d (≤-trans (Cubical.Data.Nat.Order.suc-≤-suc p) (41 , refl)) u
      ∙ cong (coHomFun∙ d f u V₀.+_) (cong (coHomFun∙ d g) (gap d p (coHomFun∙ d A.integral u))
        ∙ pres1 (snd (coHomHom∙ d g))) ∙ V₀.+IdR _
      where module V₀ = AbGroupStr (snd (H U d))

  module For (v : S.Realization) where
    u : fst (H Y 63)
    u = ∣ fst (v (5 , tt)) ∣₂

    abstract
      integral : coHomFun∙ 63 A.integral u ≡ ∣ I.s ∣₂
      integral = N.homotopy A.integral (A.φ ∘∙ Axis.V.α) (λ _ → refl) u
        ∙ sym (N.compose Axis.V.α A.φ u)
        ∙ Axis.V.reads (coHomFun∙ 63 A.φ u) (λ z →
          IntegralColumn.marked (SingleEMBasis.Window.extend 62 1 (61 , refl))
            (cong (coHomFun∙ 64 Axis.entry) (sym (snd (v (5 , tt))))
              ∙ D.natural u ∙ cong (fst V.δ) z ∙ pres1 (snd V.δ)))

      last : {U : Pointed₀} (f : U →∙ Y) (g : U →∙ I.Z) →
        coHomFun∙ 63 (translate f g) u ≡ AbGroupStr._+_ (snd (H U 63))
          (coHomFun∙ 63 f u) ∣ I.s ∘∙ g ∣₂
      last {U} f g = Shift.effect f g 63 (40 , refl) u
        ∙ cong (AbGroupStr._+_ (snd (H U 63)) (coHomFun∙ 63 f u)) (cong (coHomFun∙ 63 g) integral)
