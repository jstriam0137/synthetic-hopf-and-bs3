{-# OPTIONS --safe --cubical --guardedness #-}
module FibreCohomology where

-- Acyclicity here is a statement about the whole mapping type.
-- For an Eilenberg–Mac Lane target in degree n this includes all
-- reduced cohomology groups through degree n.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed using (Pointed₀; typ; pt)
open import Cubical.Foundations.Equiv
open import Cubical.Foundations.Isomorphism
open import Cubical.Foundations.HLevels
open import Cubical.Functions.Embedding
open import Cubical.Homotopy.Connected using (isConnected)
open import Cubical.Homotopy.Loopspace using (Ω)
open import Cubical.Algebra.AbGroup.Base using (AbGroup)
open import Cubical.Homotopy.EilenbergMacLane.Base using (EM; EM∙; hLevelEM)
open import Cubical.Homotopy.EilenbergMacLane.Properties using (Iso-EM-ΩEM+1)
open import Cubical.Data.Nat using (ℕ; suc)
open import Cubical.Data.Unit using (Unit; tt)
open import FibrewiseEmbedding using (sections; descend)

constant : (X Y : Type₀) → Y → X → Y
constant X Y y _ = y

Null : Type₀ → Type₀ → Type₀
Null X Y = isEquiv (constant X Y)

Acyclic : Type₀ → AbGroup ℓ-zero → ℕ → Type₀
Acyclic X A n = Null X (EM A n)

pull : {E B : Type₀} (f : E → B) (Y : Type₀) → (B → Y) → E → Y
pull f Y s x = s (f x)

-- Sections of maps out of each fibre are maps out of the total space.
assemble : {E B Y : Type₀} (f : E → B) →
  Iso ((b : B) → fiber f b → Y) (E → Y)
Iso.fun (assemble f) s x = s (f x) (x , refl)
Iso.inv (assemble f) t b (x , p) = t x
Iso.sec (assemble f) t = refl
Iso.ret (assemble f) s i b (x , p) = s (p i) (x , λ k → p (i ∧ k))

private
  loops : {X : Type₀} {Y : Pointed₀} →
    isEmbedding (constant X (typ Y)) → Null X (typ (Ω Y))
  loops {X} {Y} e = isoToIsEquiv (compIso (equivToIso
    (cong (constant X (typ Y)) , e (pt Y) (pt Y))) pointwise)
    where
    u = constant X (typ Y) (pt Y)
    pointwise : Iso (u ≡ u) (X → typ (Ω Y))
    pointwise = iso funExt⁻ funExt (λ _ → refl) (λ _ → refl)

  em-loop : {X : Type₀} (A : AbGroup ℓ-zero) (n : ℕ) →
    isEmbedding (constant X (EM A (suc n))) → Acyclic X A n
  em-loop {X} A n e = subst (Null X) (sym (isoToPath (Iso-EM-ΩEM+1 {G = A} n)))
    (loops {X} {EM∙ A (suc n)} e)

down : {X : Type₀} (A : AbGroup ℓ-zero) (n : ℕ) →
  Acyclic X A (suc n) → Acyclic X A n
down A n e = em-loop A n (isEquiv→isEmbedding e)

fibre : {E B : Type₀} (f : E → B) (c : isConnected 3 B)
  (A : AbGroup ℓ-zero) (n : ℕ) →
  isEmbedding (pull f (EM A (suc n))) → (b : B) → Acyclic (fiber f b) A n
fibre {B = B} f c A n e b = em-loop A n
  (descend (suc (suc n)) {B = D} c (hLevelEM A (suc n))
    (λ x → isOfHLevelΠ (suc (suc (suc n))) (λ _ → hLevelEM A (suc n))) k
    (lCancelEmbedding (Iso.fun iso₁) (sections k) e (iso→isEmbedding iso₁)) b)
  where
  Y = EM A (suc n)
  D = λ x → fiber f x → Y
  k : (b : B) → Y → D b
  k x = constant (fiber f x) Y
  iso₁ = assemble {Y = Y} f

between : {E B : Type₀} (f : E → B) (c : isConnected 3 B)
  (A : AbGroup ℓ-zero) (n : ℕ) →
  Acyclic E A (suc n) → Acyclic B A (suc n) → (b : B) → Acyclic (fiber f b) A n
between {B = B} f c A n e b = fibre f c A n
  (isEquiv→isEmbedding (rCancelIsEquiv (pull f _) (constant B _) e b))

loop-space : (X : Pointed₀) → isConnected 3 (typ X) → (A : AbGroup ℓ-zero) (n : ℕ)
  → Acyclic (typ X) A (suc n) → Acyclic (typ (Ω X)) A n
loop-space X c A n h = subst (λ Z → Acyclic Z A n) (isoToPath forget)
  (between base c A n (isoToIsEquiv unit) h (pt X))
  where
  base : Unit → typ X
  base _ = pt X
  unit : Iso (EM A (suc n)) (Unit → EM A (suc n))
  unit = iso (constant Unit _) (λ u → u tt) (λ _ → refl) (λ _ → refl)
  forget : Iso (fiber base (pt X)) (typ (Ω X))
  forget = iso snd (λ p → tt , p) (λ _ → refl) (λ _ → refl)
