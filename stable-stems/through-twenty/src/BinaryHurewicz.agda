{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module BinaryHurewicz where

-- A bounded-exponent mod-two Hurewicz test in the bottom degree.

private module BottomCohomology where
  -- The first possibly nonzero reduced cohomology group detects every
  -- homomorphism from the bottom homotopy group. No choice is required.
  open import Cubical.Foundations.Prelude
  open import Cubical.Foundations.Pointed
  open import Cubical.Foundations.Pointed.Fiber using (fiber∙)
  open import Cubical.Foundations.Isomorphism using (Iso; isoToPath)
  open import Cubical.Foundations.Equiv using (invEq; secEq)
  open import Cubical.Foundations.HLevels using (isOfHLevelRespectEquiv)
  open import Cubical.Data.Nat using (ℕ; suc; zero; +-suc)
  open import Cubical.Data.Unit using (Unit; tt)
  import Cubical.HITs.Truncation as Tr
  open import Cubical.Homotopy.Loopspace using (Ω)
  open import Cubical.Homotopy.Connected
  open import Cubical.Homotopy.Group.Base using (π; πGr; GrIso-πΩ-π)
  open import Cubical.Algebra.AbGroup.Base
  open import Cubical.Algebra.Group.Morphisms using (GroupHom)
  open import Cubical.Algebra.Group.MorphismProperties using (compGroupHom; GroupEquiv→GroupHom; GroupIso→GroupEquiv)
  open import Cubical.Cohomology.EilenbergMacLane.Base using (coHomRed; 0ₕ∙)
  open import HopfInvariantOne.Geometry.DeloopConnectivity using (deloop-connected-type)
  import HopfInvariantOne.Geometry.CofiberCohomologyExact as Exact
  import HopfInvariantOne.Geometry.CofiberCohomologyConnecting as Connecting
  import HopfInvariantOne.Geometry.LayerEvaluationConnectivity as Layer
  import FundamentalClassifier as Base

  private
    module Suspension (n : ℕ) (X : Pointed₀) (c : isConnected (suc (suc (suc n))) (typ X))
      (V : AbGroup ℓ-zero) where

      d = suc n
      U : Pointed₀
      U = Unit , tt
      q : U →∙ X
      q = const∙ _ _
      F = fiber∙ q
      a : F →∙ U
      a = fst , refl
      loops : Iso (typ (Ω X)) (typ F)
      Iso.fun loops p = tt , p
      Iso.inv loops = snd
      Iso.sec loops _ = refl
      Iso.ret loops _ = refl

      connected : isConnected (suc d) (typ F)
      connected = subst (isConnected (suc d)) (isoToPath loops) (isConnectedPath (suc d) c (pt X) (pt X))

      module E = Layer.Evaluation.Range q d d connected (isConnected→isConnectedFun (suc d) connected)
        using (cohomology-equivalence)
      module D = Connecting.Sequence {A = F} {B = U} a V d
        using (connecting-injective-if-restriction-zero)

      vanish : isContr (coHomRed (suc d) V X) → isContr (coHomRed d V (Ω X))
      vanish h = subst (λ Y → isContr (coHomRed d V Y)) (sym path) (0ₕ∙ d {G = V} {A = F} , λ x →
        sym (D.connecting-injective-if-restriction-zero (Exact.Functor.constant V d F U) x
          (isContr→isProp target _ _)))
        where
        path : Ω X ≡ F
        path = ua∙ (Cubical.Foundations.Isomorphism.isoToEquiv loops) refl
        target = isOfHLevelRespectEquiv 0
          (fst (E.cohomology-equivalence V (suc d) (n , +-suc n d) (isConnectedSubtr' n 3 c))) h

  trivial : (n : ℕ) (X : Pointed₀) (V : AbGroup ℓ-zero) →
    isConnected (suc (suc n)) (typ X) → isContr (coHomRed (suc n) V X) →
    (f : GroupHom (πGr n X) (AbGroup→Group V)) (x : π (suc n) X) → fst f x ≡ AbGroupStr.0g (snd V)
  trivial zero X V c h = Base.At.Detect.trivial X c V h
  trivial (suc n) X V c h f x = cong (fst f) (sym (secEq (fst e) x))
    ∙ trivial n (Ω X) V (isConnectedPath (suc (suc n)) c _ _) (Suspension.vanish n X c V h)
      (compGroupHom (GroupEquiv→GroupHom e) f) (invEq (fst e) x)
    where e = GroupIso→GroupEquiv (GrIso-πΩ-π {A = X} n)

  raise-connectivity : (n : ℕ) (X : Pointed₀) → isConnected (suc n) (typ X) →
    isContr (π n X) → isConnected (suc (suc n)) (typ X)
  raise-connectivity zero X c h = subst isContr (isoToPath Tr.setTruncTrunc2Iso) h
  raise-connectivity (suc n) X c h = deloop-connected-type (suc (suc n)) X (isConnectedSubtr' n 2 c)
    (raise-connectivity n (Ω X) (isConnectedPath (suc n) c _ _)
      (subst isContr (sym (isoToPath (Cubical.Homotopy.Group.Base.Iso-πΩ-π {A = X} n))) h))

private module ElementaryDetection where
  -- Detection of vanishing with arbitrary elementary abelian coefficients.
  -- The finite approximation is required only in the indicated degree.

  private module FiniteCoefficientLift where
    -- The elementary abelian case of the finite-span lifting argument.
    open import LoopCoefficients using (Ab)
    open import BinaryFrames using (Two; module In)
    import SpanLift

    module For (V : Ab) (two : Two V) where
      private module B = In V two using (Frame; adjoin; clear; initial; read; space)
      open SpanLift.For V (SpanLift.frames B.Frame B.space B.read B.initial B.clear B.adjoin) public

  open import Cubical.Foundations.Prelude
  open import Cubical.Foundations.Equiv using (_≃_; compEquiv; idEquiv; invEq; retEq)
  open import Cubical.Foundations.Isomorphism using (Iso; isoToEquiv)
  open import Cubical.Foundations.Pointed
  open import Cubical.Foundations.Pointed.Homogeneous using (→∙Homogeneous≡)
  open import Cubical.Data.Nat.Base using (ℕ; zero; suc)
  open import Cubical.Data.Sigma using (≃-×)
  open import Cubical.Data.Unit using (tt)
  open import Cubical.Data.Fin.Base using (Fin; fsuc; fzero)
  open import Cubical.Data.Fin.Properties using (Iso-FinSuc→-Fin→×)
  import Cubical.HITs.PropositionalTruncation as T
  import Cubical.HITs.SetTruncation as ST
  import Cubical.HITs.Truncation as Tr
  open import Cubical.Algebra.AbGroup.Base
  open import Cubical.Algebra.AbGroup.Instances.IntMod using (ℤ/2)
  open import Cubical.Algebra.Group.Morphisms using (IsGroupHom)
  open import Cubical.Algebra.Group.MorphismProperties using (makeIsGroupHom)
  open import Cubical.Homotopy.Loopspace using (Ω→)
  open import Cubical.Homotopy.Connected using (isConnectedPath; isConnectedSubtr')
  open import Cubical.Homotopy.EilenbergMacLane.Base using (EM; EM∙; 0ₖ)
  open import Cubical.Homotopy.EilenbergMacLane.Properties using
    (EM≃ΩEM+1; EM→ΩEM+1-0ₖ; isConnectedEM; isHomogeneousEM)
  open import Cubical.Cohomology.EilenbergMacLane.Base using (coHomRed; 0ₕ∙)
  open import StemThree.FiniteFamilyBound using (finite-choice)
  import HopfInvariantOne.Serre.FiniteCoefficientProducts as Products
  open import BinaryFrames using (Two; cube; module In)
  open import LoopCoefficients using (map; em)
  open import FiniteApproximations using (Approx)
  module LiftMap = FiniteCoefficientLift using (module For)

  private
    module P (n : ℕ) = Products.Construction (suc n) (λ _ → ℤ/2)

    one : Iso (Fin 1 → fst ℤ/2) (fst ℤ/2)
    Iso.fun one u = u fzero
    Iso.inv one x _ = x
    Iso.sec one x = refl
    Iso.ret one f i (zero , tt) = f fzero

    axes : (n : ℕ) → fst (P.Product n) ≃ fst (cube n)
    axes zero = isoToEquiv one
    axes (suc n) = compEquiv (isoToEquiv (Iso-FinSuc→-Fin→× (suc n) {A = λ _ → fst ℤ/2}))
      (compEquiv (isoToEquiv Cubical.Data.Sigma.Σ-swap-Iso) (≃-× (idEquiv _) (axes n)))

    chart : (n : ℕ) → AbGroupEquiv (P.Product n) (cube n)
    fst (chart n) = axes n
    snd (chart zero) = makeIsGroupHom (λ _ _ → refl)
    snd (chart (suc n)) = makeIsGroupHom λ f g i →
      AbGroupStr._+_ (snd ℤ/2) (f fzero) (g fzero) ,
      IsGroupHom.pres· (snd (chart n)) (λ x → f (fsuc x)) (λ x → g (fsuc x)) i

  module At (X : Pointed₀) (n : ℕ) (small : Approx (suc (suc (suc (suc n)))) (typ X))
    (zero₂ : isContr (coHomRed (suc n) ℤ/2 X)) where
    private
      d = suc n
      Null : Pointed₀ → Type₀
      Null Y = (f : typ X → typ Y) → T.∥ f ≡ (λ _ → pt Y) ∥₁

      change : {A B : Pointed₀} → A ≃∙ B → Null B → Null A
      change e null f = T.map (λ p → funExt λ x → sym (retEq (fst e) (f x))
        ∙ cong (invEq (fst e)) (funExt⁻ p x ∙ sym (snd e)) ∙ retEq (fst e) _)
        (null (λ x → fst (fst e) (f x)))

      binary : Null (EM∙ ℤ/2 d)
      binary f = Tr.rec {n = 1} T.squash₁ (λ p → T.map (cong fst)
        (Iso.fun ST.PathIdTrunc₀Iso (isContr→isProp zero₂ ST.∣ f , p ∣₂ (0ₕ∙ d))))
        (fst (isConnectedPath 1 (isConnectedSubtr' n 2 (isConnectedEM d)) (f (pt X)) (0ₖ d)))

      finite : (m : ℕ) → Null (EM∙ (cube m) d)
      finite m = subst (λ A → Null (EM∙ A d)) (fst (AbGroupPath _ _) (chart m))
        (change (P.coefficient-product-equivalence m d) (λ f →
          T.map (λ h → funExt λ x → funExt λ j → funExt⁻ (h j) x)
            (finite-choice (λ j → binary (λ x → f x j)))))

      module D (V : AbGroup ℓ-zero) (two : Two V) where
        open In V two
        module L = LiftMap.For.At V two (suc d) using (factor)
        private
          to-loops : (W : AbGroup ℓ-zero) → EM∙ W d ≃∙ Cubical.Homotopy.Loopspace.Ω (EM∙ W (suc d))
          to-loops W = EM≃ΩEM+1 d , EM→ΩEM+1-0ₖ d

        null : Null (EM∙ V d)
        null = change (to-loops V) λ u → T.rec T.squash₁ (λ { (i , v , p) →
          let g = Ω→ (map (em (suc d)) (read i)) in
          T.map (λ q → funExt λ x → sym (p x) ∙ cong (fst g) (funExt⁻ q x) ∙ snd g)
            (change (invEquiv∙ (to-loops (space i))) (finite (index i)) v) }) (L.factor small u)

    any : (V : AbGroup ℓ-zero) → Two V → isContr (coHomRed (suc n) V X)
    any V two = 0ₕ∙ d , ST.elim (λ _ → isProp→isSet (ST.squash₂ _ _))
      (λ f → T.rec (ST.squash₂ _ _) (λ p → cong ST.∣_∣₂
        (→∙Homogeneous≡ (isHomogeneousEM d) (sym p))) (D.null V two (fst f)))

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed using (Pointed₀; typ)
open import Cubical.Data.Nat.Base using (ℕ; suc; zero; _+_)
open import Cubical.Data.Nat.Order using (_≤_; ≤-refl; ≤-suc)
open import Cubical.Data.Int.Base using (pos)
open import Cubical.Data.Sigma using (Σ≡Prop)
open import Cubical.Algebra.AbGroup.Base
open import Cubical.Algebra.AbGroup.Properties using (multₗHom; _[_]ₜ; addGroupHom)
open import Cubical.Algebra.AbGroup.Instances.IntMod using (ℤ/2)
open import Cubical.Algebra.Group.Morphisms using (IsGroupHom)
open import Cubical.Algebra.Group.MorphismProperties using (idGroupHom; makeIsGroupHom; isPropIsInKer)
open import Cubical.Homotopy.Connected using (isConnected)
open import Cubical.Homotopy.Group.Base using (π)
open import Cubical.Cohomology.EilenbergMacLane.Base using (coHomRed)
open import HopfInvariantOne.Geometry.HomotopyLES using (πAb)
open import BinaryFrames using (Two)
open import FiniteApproximations using (Approx; FiniteType)

module Doubling (V : AbGroup ℓ-zero) where
  private module A = AbGroupStr (snd V)

  power : ℕ → AbGroupHom V V
  power zero = idGroupHom
  power (suc k) = addGroupHom V V (power k) (power k)

  Exponent : ℕ → Type₀
  Exponent k = (x : fst V) → fst (power k) x ≡ A.0g

  private
    E = V [ 2 ]ₜ
    eq : {x y : fst E} → fst x ≡ fst y → x ≡ y
    eq = Σ≡Prop (λ _ → isPropIsInKer (multₗHom V (pos 2)) _)
    two : Two E
    two (x , h) = eq (cong (x A.+_) (sym (A.+IdR x)) ∙ h)

    image : (k : ℕ) → Exponent (suc k) → AbGroupHom V E
    fst (image k p) x = fst (power k) x , cong (fst (power k) x A.+_) (A.+IdR _) ∙ p x
    snd (image k p) = makeIsGroupHom λ x y → eq (IsGroupHom.pres· (snd (power k)) x y)

  -- If every map to V[2] is trivial, a uniform power-of-two
  -- exponent forces V itself to be trivial.
  reduce : ((f : AbGroupHom V E) → Two E → (x : fst V) → fst f x ≡ AbGroupStr.0g (snd E)) →
    (k : ℕ) → Exponent k → isContr (fst V)
  reduce h zero p = A.0g , λ x → sym (p x)
  reduce h (suc k) p = reduce h k (λ x → cong fst (h (image k p) two x))

module At (X : Pointed₀) (n : ℕ) (c : isConnected (3 + n) (typ X))
  (small : Approx (5 + n) (typ X)) (vanish : isContr (coHomRed (2 + n) ℤ/2 X)) where
  private
    module A = Doubling (πAb n X) using (Exponent; reduce)
    module D = ElementaryDetection.At X (suc n) small vanish using (any)

  group : (k : ℕ) → A.Exponent k → isContr (π (2 + n) X)
  group = A.reduce (λ f two → BottomCohomology.trivial (suc n) X _ c (D.any _ two) f)

  step : (k : ℕ) → A.Exponent k → isConnected (4 + n) (typ X)
  step k p = BottomCohomology.raise-connectivity (2 + n) X c (group k p)

module Range (X : Pointed₀) (n k : ℕ) (start : isConnected (3 + n) (typ X)) (small : FiniteType (typ X)) where
  Exponents : ℕ → Type₀
  Exponents d = (i : ℕ) → i ≤ d → Doubling.Exponent (πAb (i + n) X) k

  Acyclic : ℕ → Type₀
  Acyclic d = (i : ℕ) → i ≤ d → isContr (coHomRed (2 + (i + n)) ℤ/2 X)

  through : (d : ℕ) → Exponents d → Acyclic d → isConnected (4 + (d + n)) (typ X)
  through zero e v = At.step X n start (small _) (v zero ≤-refl) k (e zero ≤-refl)
  through (suc d) e v = At.step X (suc (d + n))
    (through d (λ i h → e i (≤-suc h)) (λ i h → v i (≤-suc h)))
    (small _) (v (suc d) ≤-refl) k (e (suc d) ≤-refl)
