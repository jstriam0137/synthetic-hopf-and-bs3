{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality #-}
module LengthFiveTest where

-- Pullback along the length-five representative is an equivalence
-- with every coefficient group of exponent five in degree 22.

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.Equiv
import Cubical.HITs.SetTruncation as ST
import TruncationColumn

private module ColumnCoordinates where
  -- For a normalized word class, twisting the two suspension
  -- coordinates by a coefficient map preserves the coordinate tests.
  open import Cubical.Foundations.Isomorphism using (Iso; invIso; isoToIsEquiv; isoToEquiv)
  open import Cubical.Foundations.Pointed.Homogeneous using (isHomogeneousPath; →∙Homogeneous≡)
  open import Cubical.Data.Nat.Base using (ℕ; suc; _+_)
  open import Cubical.Functions.Embedding using (Embedding-into-hLevel→hLevel; isEquiv→isEmbedding)
  open import Cubical.HITs.Sn using (S₊∙)
  open import Cubical.HITs.Susp using (Susp∙; toSuspPointed; ΩSuspAdjointIso)
  open import Cubical.Homotopy.Loopspace using (Ω; Ω→; Ω→∘)
  open import Cubical.Algebra.AbGroup.Base using (AbGroup)
  open import Cubical.Homotopy.EilenbergMacLane.Base using (EM∙; hLevelEM)
  open import Cubical.Homotopy.EilenbergMacLane.Properties using (EM≃ΩEM+1∙)
  open import Cubical.Cohomology.EilenbergMacLane.Base using (coHom≅coHomRed)
  open import Cubical.Cohomology.EilenbergMacLane.Groups.Sn using (isSet-Sn→∙EM)
  open import Cubical.ZCohomology.Base using (coHomK-ptd)
  open import CohomologyCoordinates using (Coordinates; realize; module With)
  open import ColumnShift using (Component; cancel)
  import CoefficientShift
  import PowerLoop

  module Entry (n : ℕ) (A : AbGroup ℓ-zero) where
    module P = PowerLoop.At n
    X = S₊∙ (suc n)
    R = S₊∙ (2 + n)
    Y = EM∙ A (2 + n)
    module Up = TruncationColumn.On R (3 + n) Y
    module Low = TruncationColumn.On X (2 + n) (Ω Y)

    scale : (P.Y →∙ Y) → P.X →∙ Ω Y
    scale f = Ω→ f ∘∙ P.σ

    abstract
      set : isSet (P.Y →∙ Y)
      set = Embedding-into-hLevel→hLevel 1
        (Up.restrict , isEquiv→isEmbedding (Up.At.equivalence (hLevelEM A (2 + n))))
        (isSet-Sn→∙EM A (2 + n))

      scaled : isEquiv scale
      scaled = lCancelIsEquiv Low.restrict scale
        (subst isEquiv (funExt (λ f → →∙Homogeneous≡ (isHomogeneousPath _ _) refl))
          (snd (compEquiv (Up.restrict , Up.At.equivalence (hLevelEM A (2 + n)))
            (isoToEquiv (invIso ΩSuspAdjointIso)))))
        (Low.At.equivalence (hLevelEM A (2 + n) _ _))

      test : {T : Type} (f : (P.Y →∙ Y) → T) →
        isEquiv (λ a → ST.∣ f a ∣₂) → Component f
      test f h = rCancelIsEquiv (ST.map f) ST.∣_∣₂ h
        (isoToIsEquiv (invIso (ST.setTruncIdempotentIso set)))

  module _ {X K Z : Pointed₀} where
    abstract
      natural : (f : K →∙ Z) (g : X →∙ Ω K) →
        Iso.inv ΩSuspAdjointIso (f ∘∙ Iso.fun ΩSuspAdjointIso g) ≡ Ω→ f ∘∙ g
      natural f g = →∙Homogeneous≡ (isHomogeneousPath _ _) (funExt λ x →
        Ω→∘ f (Iso.fun ΩSuspAdjointIso g) (fst (toSuspPointed X) x)
          ∙ cong (fst (Ω→ f)) (cong (λ h → fst h x) (Iso.ret ΩSuspAdjointIso g)))

  module At (d k : ℕ) (A : AbGroup ℓ-zero) where
    n = 2 + k
    m = d + n
    X = S₊∙ d
    R = Susp∙ (typ X)
    B = Ω R
    Z = coHomK-ptd n
    K = coHomK-ptd m
    Y = EM∙ A m
    module D = CoefficientShift.On d k A

    input : (Z ≃∙ (X →∙ K ∙)) → (typ B → typ Z) → (Q : Pointed₀) →
      (K →∙ Q) → typ B → X →∙ Q
    input e a Q f w = f ∘∙ fst (≃∙map e) (a w)

    abstract
      reads : (e : Z ≃∙ (X →∙ K ∙)) (a : typ B → typ Z) → Coordinates n a (EM∙ A n) →
        isEquiv (λ (f : K →∙ Y) → ST.∣ input e a Y f ∣₂)
      reads e a coord = snd (compEquiv (D.shift e , D.shifts e)
        (realize n a (X →∙ Y ∙) , subst (Coordinates n a) (sym (With.sphere A d n)) coord))

  module Test (j : ℕ) (A : AbGroup ℓ-zero) (X : Pointed₀) where
    module E = Entry j A
    module P = E.P
    open E using (Y; scale)
    Q = EM∙ A (suc j)
    R = Susp∙ (typ X)
    B = Ω R
    shift : Q ≡ Ω Y
    shift = EM≃ΩEM+1∙ (suc j)

    module Input (a : typ B → X →∙ P.X) where
      t : typ B → R →∙ P.Y
      t w = Iso.fun ΩSuspAdjointIso (P.σ ∘∙ a w)
      left : (P.Y →∙ Y) → typ B → R →∙ Y
      left f w = f ∘∙ t w
      project : (typ B → R →∙ Y) → (typ B → X →∙ Ω Y)
      project g w = Iso.inv ΩSuspAdjointIso (g w)

      Good : Pointed₀ → Type
      Good Z = isEquiv (λ (f : P.X →∙ Z) → ST.∣ (λ (w : typ B) → f ∘∙ a w) ∣₂)

      abstract
        proof : Good Q → Component left
        proof h = cancel project left (E.test (λ f → project (left f)) (subst isEquiv (funExt λ (f : P.Y →∙ Y) →
          cong ST.∣_∣₂ (funExt λ (w : typ B) → →∙Homogeneous≡ {f∙ = scale f ∘∙ a w} {g∙ = project (left f) w} (isHomogeneousPath _ _)
            (sym (cong fst (natural f (P.σ ∘∙ a w)))))) (snd (compEquiv (scale , E.scaled)
              (_ , subst Good shift h))))) (snd (equivΠCod (λ _ → isoToEquiv (invIso ΩSuspAdjointIso))))

    module Output (b : B →∙ P.X) where
      v = P.σ ∘∙ b
      right : (P.Y →∙ Y) → B →∙ Ω Y
      right f = Ω→ f ∘∙ v

      private
        forget : (Z : Pointed₀) → Type
        forget Z = isEquiv (ST.map (λ (f : B →∙ Z) → fst f))
        known : forget Q
        known = snd (invEquiv (fst (coHom≅coHomRed j A B)))

      abstract
        proof : Coordinates (suc j) (fst b) Q → Component right
        proof h = lCancelIsEquiv (ST.map (λ (f : B →∙ Ω Y) → fst f)) (ST.map right)
          (rCancelIsEquiv (λ x → ST.map (λ (f : B →∙ Ω Y) → fst f) (ST.map right x)) ST.∣_∣₂ (snd (compEquiv (scale , E.scaled)
            (realize (suc j) (fst b) (Ω Y) , subst (Coordinates (suc j) (fst b)) shift h)))
            (isoToIsEquiv (invIso (ST.setTruncIdempotentIso E.set))))
          (subst forget shift known)

open import Cubical.Algebra.AbGroup.Base using (AbGroup; AbGroup→Group)
open import Cubical.Homotopy.EilenbergMacLane.Base using (EM∙)
open import CohomologyCoordinates using (Coordinates; transport-coordinates)
open import LoopDetection using (Killed)
open import StemSeven.TorsionTransfer using (inverse)
open import WordRange using (_▻_)
open import ColumnShift using (Connected)
open import LengthFive
import OddJames

module Test (A : AbGroup ℓ-zero) (h : Killed 5 (AbGroup→Group A)) where
  module M = C.WithCoefficients 5 A h
  module R₀ = F.W.At A
  module E = ColumnCoordinates.Test 19 A S
  module I = E.Input (λ w → fst (≃∙map Step.e) (a w))
  module O = E.Output b
  module J = TruncationColumn.Integral 20 A

  abstract
    coord₄ : Coordinates 16 a (EM∙ A 16)
    coord₄ = transport-coordinates W.encode 16 (P.power 3) (EM∙ A 16) (M.coordinates 3)

    coord₅ : Coordinates 20 (fst b) (EM∙ A 20)
    coord₅ = transport-coordinates W.encode 20 (P.power 4) (EM∙ A 20) (M.coordinates 4)

    input : I.Good (EM∙ A 20)
    input = ColumnCoordinates.At.reads 4 14 A Step.e a coord₄

    small : Connected (U → R →∙ EM∙ A 22)
    small = subst (λ Z → Connected (U → Z))
      (sym (OddJames.On.sphere A 5 17)) (R₀.L.away 4 0 2 refl)

    regular : isEquiv (H.A.At.A.W.compare (EM∙ A 20))
    regular = R₀.R.H.promote 20 all
      where
      open R₀ using (away)
      all : R₀.R.H.C.All 20
      all = R₀.through
        ▻ away 0 0 2 refl
        ▻ away 0 1 1 refl
        ▻ away 0 2 0 refl
        ▻ M.column 0 (inverse 5 2 3 1 refl)
        ▻ away 1 0 2 refl
        ▻ away 1 1 1 refl
        ▻ away 1 2 0 refl
        ▻ M.column 1 (inverse 5 3 2 1 refl)
        ▻ away 2 0 2 refl
        ▻ away 2 1 1 refl
        ▻ away 2 2 0 refl
        ▻ M.column 2 (inverse 5 4 4 3 refl)
        ▻ away 3 0 2 refl
        ▻ away 3 1 1 refl
        ▻ away 3 2 0 refl

module With (link : Link) where
  module D₀ = H.With t v link
  open D₀ using (u; T) public
  Source = D₀.W
  module At (A : AbGroup ℓ-zero) (h : Killed 5 (AbGroup→Group A)) where
    open Test A h
    module V = D₀.Row.Given 20 A J.connected J.groupoid small
      (I.proof input) (O.proof coord₅) regular
    abstract
      test : isEquiv (λ (f : T →∙ EM∙ A 22) → f ∘∙ u)
      test = V.test
