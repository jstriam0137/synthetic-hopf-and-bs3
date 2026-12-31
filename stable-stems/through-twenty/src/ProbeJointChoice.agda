{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality #-}
module ProbeJointChoice where

-- Pass the unique real-projective track to the common character on
-- the two higher transgressions. No compatibility choice on the
-- integral comparison homotopy is required.

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Algebra.AbGroup.Instances.IntMod using (ℤ/2)
open import SuspendedProjectiveClass using (K)

private module ProbeRealTrack where
  -- The fourth power on RP∞ is the reduction of the square of the
  -- integral Bockstein. Its comparison track is independent of the
  -- identification of that Bockstein with Sq¹ after reduction.

  open import Cubical.Homotopy.EilenbergMacLane.Properties using (isHomogeneousEM)

  private module TopSquareTracks where
    -- The top square is insensitive to the choice of a homotopy.
    -- At the zero point this follows from instability one degree below.
    -- Additivity transports the conclusion to all other basepoints.

    open import Cubical.Foundations.Pointed.Homogeneous using (→∙Homogeneous≡Path)
    open import Cubical.Foundations.GroupoidLaws using (rUnit; assoc; rCancel; lUnit; cong-∙)
    open import Cubical.Foundations.Equiv using (invEq; secEq)
    open import Cubical.Data.Nat using (ℕ; suc; _+_)
    open import Cubical.Data.Nat.Order using (≤-refl; _<_)
    open import Cubical.Homotopy.Loopspace using (Ω; Ω→)
    open import Cubical.Homotopy.EilenbergMacLane.GroupStructure using (_+ₖ_; assocₖ; lUnitₖ)
    open import Cubical.Homotopy.EilenbergMacLane.Order2 using (+ₖ≡id-ℤ/2)
    open import HopfInvariantOne.Geometry.CircleSuspensionStability using
      (cup-loop-equivalence; cup-loop; cup-loop-zero)
    open import HopfInvariantOne.Geometry.SteenrodConnecting using (Sq⁺∙; Sq⁺-loop-point)
    open import HopfInvariantOne.SteenrodSource.SqExtended using (Sq⁺; Sq⁺-additive; Sq⁺-above)

    private
      strip : {Y : Type} {y z : Y} (e : y ≡ z) (v : y ≡ y) → sym e ∙∙ v ∙∙ e ≡ refl → v ≡ refl
      strip {y = y} e v = J (λ z e → sym e ∙∙ v ∙∙ e ≡ refl → v ≡ refl) (λ t → rUnit v ∙ t) e

      translated : {X Y : Type} (f g : X → Y) (e : f ≡ g) {x : X} (v : x ≡ x) →
        cong f v ≡ refl → cong g v ≡ refl
      translated f g e v = subst (λ h → cong h v ≡ refl) e

    private
      module Additive {X Y : Type} (e : X) (op : X → X → X) (z : (x : X) → op x x ≡ e)
        (t : Y → Y → Y) (tt : (x y : Y) → t x (t x y) ≡ y)
        (f : X → Y) (add : (x y : X) → f (op x y) ≡ t (f x) (f y))
        (base : (p : e ≡ e) → cong f p ≡ refl) where
        abstract
          around : (x : X) (p : x ≡ x) → cong f p ≡ refl
          around x p = translated (λ y → t (f x) (t (f x) (f y))) f (funExt λ y → tt (f x) (f y))
            p (cong (cong (t (f x))) adjusted)
            where
            zero : cong f (cong (op x) p) ≡ refl
            zero = subst (λ u → (q : u ≡ u) → cong f q ≡ refl) (sym (z x)) base (cong (op x) p)
            adjusted : cong (λ y → t (f x) (f y)) p ≡ refl
            adjusted = translated (λ y → f (op x y)) (λ y → t (f x) (f y)) (funExt (add x)) p zero

          point : {x y : X} (p q : x ≡ y) → cong f p ≡ cong f q
          point p q = rUnit (cong f p)
            ∙ cong (cong f p ∙_) (sym (around _ (sym p ∙ q)) ∙ cong-∙ f (sym p) q)
            ∙ assoc (cong f p) (sym (cong f p)) (cong f q)
            ∙ cong (_∙ cong f q) (rCancel (cong f p)) ∙ sym (lUnit (cong f q))

    module Above (n i : ℕ) (h : n < i) where
      private
        T = typ (K (suc n))
        m = suc (n + i)
        Q = typ (K m)
        f = Sq⁺ (suc n) i
        g = Sq⁺∙ (suc n) i

        abstract
          through : (x : typ (K n)) → fst (Ω→ g) (cup-loop n x) ≡ refl
          through x = Sq⁺-loop-point n i x ∙ cong (cup-loop (n + i)) (Sq⁺-above n i h x)
            ∙ cup-loop-zero (n + i)

          base : (p : typ (Ω (K (suc n)))) → cong f p ≡ refl
          base p = strip (snd g) (cong f p)
            (cong (fst (Ω→ g)) (sym (secEq (cup-loop-equivalence n) p))
              ∙ through (invEq (cup-loop-equivalence n) p))

          twice : (x y : Q) → x +ₖ (x +ₖ y) ≡ y
          twice x y = assocₖ m x x y ∙ cong (_+ₖ y) (+ₖ≡id-ℤ/2 m x) ∙ lUnitₖ m y

        module A = Additive {T} {Q} (pt (K (suc n))) (_+ₖ_ {G = ℤ/2} {n = suc n}) (+ₖ≡id-ℤ/2 (suc n))
          (_+ₖ_ {G = ℤ/2} {n = m}) twice f (Sq⁺-additive (suc n) i) base

      abstract
        same : {X : Pointed₀} {u v : X →∙ K (suc n)} (p q : u ≡ v) →
          cong (g ∘∙_) p ≡ cong (g ∘∙_) q
        same p q = →∙Homogeneous≡Path (isHomogeneousEM {G = ℤ/2} m) _ _
          (λ a b x → A.point (λ k → fst (p k) x) (λ k → fst (q k) x) a b)

    open Above 1 2 ≤-refl public using (same)

  open import Cubical.Foundations.Pointed.Homogeneous using (→∙Homogeneous≡)
  open import Cubical.Foundations.Isomorphism using (Iso)
  open import Cubical.Cohomology.EilenbergMacLane.Base using (0ₕ∙)
  open import Cubical.ZCohomology.Properties using (isHomogeneousKn)
  open import Cubical.ZCohomology.RingStructure.CupProduct using (_⌣ₖ_)
  open import Cubical.ZCohomology.RingStructure.RingLaws using (⌣ₖ-0ₖ)
  open import Cubical.Relation.Nullary using (¬_)
  import Cubical.HITs.PropositionalTruncation as T
  import Cubical.HITs.SetTruncation as ST
  open import HopfInvariantOne.SteenrodSource.SqExtended using (Sq⁺-top)
  open import HopfInvariantOne.Geometry.SteenrodConnecting using (Sq⁺∙)
  import ProbeRealAxis as R
  import ProbeSuspendedReal as U
  import SphereReductionDomain

  import IntegralSuspensionTrack
  import ReductionCupTwo as Cup
  open ST using (∣_∣₂)

  module I = SphereReductionDomain.At 1 using (Z; s)
  module J₀ = SphereReductionDomain.At 3 using (Z; s)
  module L = SphereReductionDomain.At 53 using (s)
  module M = SphereReductionDomain.At 54 using (Z)

  module On (b : R.base →∙ I.Z) (live : ¬ (∣ I.s ∘∙ b ∣₂ ≡ 0ₕ∙ 2)) where
    private
      u : R.base →∙ J₀.Z
      u = (λ x → fst b x ⌣ₖ fst b x) , cong (fst b (pt R.base) ⌣ₖ_) (snd b) ∙ ⌣ₖ-0ₖ 2 2 _
      module S = IntegralSuspensionTrack.From R.base 4 (2 , refl) u using (agrees; raise)

      abstract
        product : Sq⁺∙ 2 2 ∘∙ (I.s ∘∙ b) ≡ J₀.s ∘∙ u
        product = →∙Homogeneous≡ (isHomogeneousEM {G = ℤ/2} 4) (funExt λ y →
          Sq⁺-top 2 (fst (I.s ∘∙ b) y) ∙ sym (Cup.At.reads 0 (fst b y) (fst b y)))

    Path₁ = I.s ∘∙ b ≡ Sq⁺∙ 1 1 ∘∙ R.t
    abstract
      exists : T.∥ Path₁ ∥₁
      exists = Iso.fun ST.PathIdTrunc₀Iso (R.nonzero _ live)

      reduction : Path₁ → (Sq⁺∙ 52 2 ∘∙ (Sq⁺∙ 51 1 ∘∙ U.v)) ≡ L.s ∘∙ S.raise 50
      reduction t = U.twice ∙ cong (U.A.up 50 4) (sym (cong (Sq⁺∙ 2 2 ∘∙_) t) ∙ product)
        ∙ sym (S.agrees 50)

      same : (p q : Path₁) → reduction p ≡ reduction q
      same p q = cong (λ z → U.twice ∙ cong (U.A.up 50 4) (sym z ∙ product)
        ∙ sym (S.agrees 50)) (TopSquareTracks.same p q)

    module For (β : K 54 →∙ M.Z) (reduces : β ∘∙ L.s ≡ const∙ _ _) where
      private
        abstract
          after : β ∘∙ (L.s ∘∙ S.raise 50) ≡ const∙ _ _
          after = sym (∘∙-assoc β L.s (S.raise 50)) ∙ cong (_∘∙ S.raise 50) reduces
            ∙ →∙Homogeneous≡ (isHomogeneousKn 55) refl

      abstract
        null : Path₁ → β ∘∙ (Sq⁺∙ 52 2 ∘∙ (Sq⁺∙ 51 1 ∘∙ U.v)) ≡ const∙ _ _
        null p = cong (β ∘∙_) (reduction p) ∙ after

        unique : (p q : Path₁) → null p ≡ null q
        unique p q = cong (λ z → cong (β ∘∙_) z ∙ after) (same p q)

open import Cubical.HITs.SetTruncation using (∣_∣₂)
open import Cubical.Relation.Nullary using (¬_)
open import Cubical.Homotopy.Connected using (isConnected; isConnectedSubtr)
open import Cubical.Homotopy.EilenbergMacLane.Properties using (isConnectedEM)
open import Cubical.ZCohomology.Properties using (isHomogeneousKn; isConnectedKn)
open import Cubical.Cohomology.EilenbergMacLane.Base using (coHomFun∙; 0ₕ∙)
open import HopfInvariantOne.Geometry.SteenrodConnecting using (Sq⁺∙; SqRed⁺)
open import ProbeCalibratedSpace using (Integral)
open import ProbeCalibratedBasis using (Y; R; κ₂; κ₃)
open import ProbeComparisonEntries using (jv)
open import ProbeComparisonProduct using (_∧c_)
open import TowerProbe using (G)
open import TowerProbeComparison using (pair; g; X)
open import AdamsTerms using (H)
open import ProbeCharacter using (χ)
import HopfInvariantOne.Geometry.CofiberCohomologyExact as Exact
import ProbeCalibratedSpace as C
import ProbeSuspendedReal as A
module P = ProbeRealTrack
import ProbeJointInput as J₀
import ProbeJointMark
open import ProbeJointMark using (Agrees; Balanced)
import MeasuredFibreClass as Mark
open J₀ using (d; module I; module L)

abstract
  connected : isConnected 43 (typ Y)
  connected = isConnectedSubtr 43 9 (isConnectedEM 51) ∧c
    (isConnectedSubtr 43 11 (isConnectedEM 53) ∧c isConnectedSubtr 43 17 (isConnectedEM 59))

  read : (z : fst (H X 54)) → fst A.ψ (coHomFun∙ 54 jv z) ≡ fst A.χ (coHomFun∙ 54 d z)
  read z = cong (fst A.χ) (Exact.Functor.compose ℤ/2 54 A.v jv z)

module Given (a : Integral)
  (at-zero : (y : typ A.T) → fst (fst a) (fst (g ∘∙ d) y) ≡ pt L.Z)
  (β₁ : K 1 →∙ P.I.Z) (live : ¬ (∣ P.I.s ∘∙ β₁ ∣₂ ≡ 0ₕ∙ 2))
  (β : K 54 →∙ I.Z) (reduces : β ∘∙ P.L.s ≡ const∙ _ _)
  (c : G →∙ I.Z)
  (on-axis : (y : typ A.T) → fst c (fst (g ∘∙ d) y) ≡
    fst (β ∘∙ (Sq⁺∙ 52 2 ∘∙ (Sq⁺∙ 51 1 ∘∙ A.v))) y)
  (conn : isConnected 42 (typ X))
  (pull : coHomFun∙ 55 (C.Using.q a) R ≡ ∣ I.s ∘∙ (c ∘∙ g) ∣₂) (test : χ X) where
  private
    module V = P.On β₁ live using (module For; Path₁; exists)
    module W = V.For β reduces
    module N = J₀.On a at-zero using (null)
    module M = C.Using a using (module From; q)
    module G₀ = ProbeJointMark.On I.Z Y I.s R (isHomogeneousKn 55) J₀.homogeneous
      (isConnectedSubtr 43 13 (isConnectedKn 54)) connected (c ∘∙ g) M.q conn pull test
      using (module AtProbe)

    Null = (β ∘∙ (Sq⁺∙ 52 2 ∘∙ (Sq⁺∙ 51 1 ∘∙ A.v))) ≡ const∙ _ _
    extend : Null → pair (c ∘∙ g) M.q ∘∙ d ≡ const∙ _ _
    extend t = N.null c λ y → on-axis y ∙ λ i → fst (t i) y

  module At (U : Pointed₀) (p : U →∙ G) (null : (x : typ U) → fst c (fst p x) ≡ pt I.Z) where
    open M.From U p
    private
      module L₀ = G₀.AtProbe A.T A.χ d V.Path₁ V.exists (λ v → extend (W.null v))
        (λ v w → cong extend (W.unique v w)) D to-X (λ y → null (fst y))
        using (five; four-one; together)

    abstract
      second : ((x : fst (H X 54)) → fst test (SqRed⁺ 54 5 x) ≡ fst A.ψ (coHomFun∙ 54 jv x)) →
        Mark.Mark f to-X test κ₂
      second five = L₀.five (λ x → five x ∙ read x)

      third : ((x : fst (H X 54)) → fst test (SqRed⁺ 55 4 (SqRed⁺ 54 1 x)) ≡
          fst A.ψ (coHomFun∙ 54 jv x)) → Mark.Mark f to-X test κ₃
      third four-one = L₀.four-one (λ x → four-one x ∙ read x)

      together : (r : (x : fst (H X 54)) → fst test (SqRed⁺ 54 5 x) ≡ fst A.ψ (coHomFun∙ 54 jv x))
        (s : (x : fst (H X 54)) → fst test (SqRed⁺ 55 4 (SqRed⁺ 54 1 x)) ≡
          fst A.ψ (coHomFun∙ 54 jv x))
        (ψ : χ W) → Agrees ψ (second r) → Agrees ψ (third s) → Balanced f R ψ
      together r s = L₀.together (λ x → r x ∙ read x) (λ x → s x ∙ read x)
