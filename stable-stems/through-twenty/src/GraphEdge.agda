{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality #-}
module GraphEdge where

-- The first graph evaluation is still an equivalence for a 2-type.
-- For the second evaluation use the degree obstruction on the
-- bottom sphere, so surjectivity suffices.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.Pointed.Homogeneous
open import Cubical.Foundations.Equiv
open import Cubical.Foundations.HLevels
open import Cubical.Data.Nat.Base using (ℕ; _+_)
open import Cubical.Functions.Surjection using (isSurjection)
import Cubical.HITs.PropositionalTruncation as T
import Cubical.HITs.SetTruncation as ST
open import Cubical.HITs.Susp using (Susp∙)
open import Cubical.Homotopy.Loopspace using (Ω)
open import Cubical.Homotopy.Connected using (isConnected; isConnectedPath; isConnectedFun)
open import Cubical.Homotopy.Group.Base using (π'Gr)
open import ColumnShift using (Connected; by-equiv)
open import LoopDetection using (Killed)
open import CoprimeLoops using (Cancel)
import GraphTrace
import SectionDimension
import FibreTranslation
open import Cubical.HITs.Sn using (S₊∙)

abstract
  along : {X Y : Type} → X ≃ Y → Connected X → Connected Y
  along (f , e) = isOfHLevelRespectEquiv 0 (ST.map f , by-equiv _ e)

  onto : {X Y : Type} (f : X → Y) → isSurjection f → Connected X → Connected Y
  onto f s c = ST.map f (fst c) , ST.elim (λ _ → isProp→isSet (ST.squash₂ _ _))
    (λ y → T.rec (ST.squash₂ _ _) (λ { (v , p) → cong (ST.map f) (snd c ST.∣ v ∣₂)
      ∙ cong ST.∣_∣₂ p }) (s y))

module At (X : Pointed₀) (c : isConnected 5 (typ (Ω (Susp∙ (typ (Susp∙ (typ X))))))) (Z : Pointed₀) where
  module G = GraphTrace.On X c
  module L = G.At Z
  open L using (C; Y; T; s; start; view; middle; module I; module H; module Q)
  open L.A.W using (read)
  open G using (B)
  abstract
    readout : (n : ℕ) → isOfHLevel (4 + n) (typ Z) → isOfHLevel 4 C →
      isEquiv start
    readout n height small = snd (compEquiv view (_ , test))
      where
      l : ℕ
      l = 4 + n
      y : isOfHLevel l (typ Y)
      y = isOfHLevelPath l height _ _
      vals : isOfHLevel l T
      vals = isOfHLevelΣ l (isOfHLevelΠ l (λ _ → height))
        (λ _ → isOfHLevelPath l height _ _)
      level : (x : typ B) → isOfHLevel l (fiber (read x) (read x (s x)))
      level x = isOfHLevelΣ l (isOfHLevelΣ l vals (λ _ → isOfHLevelPath l y _ _))
        λ _ → isOfHLevelPath l (isOfHLevelΠ l (λ _ → isOfHLevelPath l y _ _)) _ _
      test : isEquiv (λ (a : I.J) → a refl)
      test = SectionDimension.At.evaluate refl
        (λ x → fiber (read x) (read x (s x))) (λ x → s x , refl) c Q.homogeneous n level
        (isOfHLevelRespectEquiv 4 view small)

    height : (n : ℕ) → isOfHLevel (4 + n) (typ Z) → isOfHLevel 4 C →
      (t : typ (Ω B)) → isOfHLevel 4 (H.d t ≡ H.d t)
    height n u small = SectionDimension.At.height refl (λ t → H.d t ≡ H.d t) (λ _ → refl)
      (isConnectedPath 4 c _ _) (isHomogeneousPath _ _) n
      (λ t → isOfHLevelPath l (isOfHLevelΣ l y
        (λ _ → isOfHLevelΠ l (λ _ → isOfHLevelPath l y _ _))) _ _)
      (isOfHLevelRespectEquiv 4 (compEquiv (start , readout n u small) (invEquiv middle)) small)
      where
      l : ℕ
      l = 4 + n
      y : isOfHLevel l (typ L.L)
      y = isOfHLevelPath l (isOfHLevelPath l u _ _) _ _

module On (d k : ℕ) (Xh : isHomogeneous (S₊∙ (2 + d))) (c : isConnected 5 (typ (Ω (S₊∙ (4 + d)))))
    (Z : Pointed₀) where
  X = S₊∙ (2 + d)
  B = Ω (S₊∙ (4 + d))
  module M = At X c Z
  open M.L using (C; Class; start; middle; module H; L)
  j = M.L.A.j
  G = π'Gr (1 + d) (X →∙ Ω B ∙)
  private
    module F = FibreTranslation.On d k {Y = Ω B} Xh (isHomogeneousPath _ refl) (fst j)
    R : Type → Type
    R W = let b : Σ[ a ∈ typ L ] (W → a ≡ pt L)
              b = pt L , (λ _ → refl)
          in b ≡ b

    gate : Cancel k d (H.F →∙ Ω (Ω L) ∙) → (z : H.Here) → Cancel k d (H.Here , z)
    gate a z = subst (Cancel k d) (ua∙ {A = H.F →∙ Ω (Ω L) ∙} {B = H.Here , fst H.local (const∙ _ _)}
      H.local refl ∙ isHomogeneousPath _ _ z) a

  abstract
    vanish : isConnectedFun 4 (fst j) → Killed k G → Cancel k d (H.F →∙ Ω (Ω L) ∙)
      → (n : ℕ) → isOfHLevel (4 + n) (typ Z) → isOfHLevel 4 C → Connected C → Connected Class
    vanish cj exponent e n h u v = along (invEquiv H.local) (onto (λ (s : H.S) → s refl)
      (F.evaluate exponent cj R (M.height n h u) refl (snd j) (gate e))
      (along (compEquiv (start , M.readout n h u) (invEquiv middle)) v))
