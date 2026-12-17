{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module TorsionRestriction where

-- Propagate a coefficient-three obstruction through a restriction
-- and then through each fibre and loop space.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Function using (_∘_; idfun)
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.Equiv
open import Cubical.Foundations.Isomorphism
open import Cubical.Foundations.HLevels
open import Cubical.Functions.Embedding
open import Cubical.Data.Nat using (ℕ; suc; zero)
open import Cubical.Data.Unit using (Unit; tt)
open import Cubical.Homotopy.Connected using (isConnected)
open import Cubical.Homotopy.Loopspace using (Ω)
open import Cubical.Algebra.AbGroup.Base using (AbGroup)
open import Cubical.Homotopy.EilenbergMacLane.Base using (EM; EM∙; 0ₖ; hLevelEM)
open import Cubical.Homotopy.EilenbergMacLane.Properties
  using (Iso-EM-ΩEM+1; EM→ΩEM+1; EM→ΩEM+1-hom; isHomogeneousEM)
open import Cubical.Homotopy.EilenbergMacLane.GroupStructure using (_+ₖ_; cong₂+₁; cong₂+₂)
import Cubical.HITs.PropositionalTruncation as T
open import FibreCohomology using (assemble; pull; Acyclic; constant)
open import FibrewiseEmbedding using (sections)
open import TorsionSections using (Loops; Kills; module Over)
import TripleEM

module On (A : AbGroup ℓ-zero) where
  open TripleEM.On A using (triple)
  Y = EM A
  zero' = 0ₖ {G = A}

  private
    law : (n : ℕ) (x : EM A n) →
      EM→ΩEM+1 n x ∙ (EM→ΩEM+1 n x ∙ EM→ΩEM+1 n x) ≡ EM→ΩEM+1 n (triple n x)
    law n x = cong (EM→ΩEM+1 n x ∙_) (sym (EM→ΩEM+1-hom n x x)) ∙ sym (EM→ΩEM+1-hom n x _)

  abstract
    triple-zero : (n : ℕ) → triple (suc n) (zero' (suc n)) ≡ zero' (suc n)
    triple-zero zero = refl
    triple-zero (suc n) = refl

    triple-loop : (n : ℕ) (x : Y n) →
      PathP (λ i → triple-zero n i ≡ triple-zero n i)
        (cong (triple (suc n)) (EM→ΩEM+1 n x)) (EM→ΩEM+1 n (triple n x))
    triple-loop zero x = let p = EM→ΩEM+1 0 x in
      cong₂+₁ p (cong₂ (_+ₖ_ {G = A} {n = 1}) p p) ∙ cong (p ∙_) (cong₂+₁ p p) ∙ law 0 x
    triple-loop (suc n) x = let p = EM→ΩEM+1 (suc n) x in
      cong₂+₂ n p (cong₂ (_+ₖ_ {G = A} {n = suc (suc n)}) p p) ∙ cong (p ∙_) (cong₂+₂ n p p) ∙ law (suc n) x

  module At (n : ℕ) where
    Z = Y (suc n)
    ptZ = zero' (suc n)
    D : {B : Type₀} → (B → Z) → B → Z
    D f x = triple (suc n) (f x)

    Bound : (B : Pointed₀) → Type₀
    Bound B = Kills (λ (s : typ B → Y n) → s (pt B)) (triple n ∘_)

    private
      loop : {B : Type₀} → (B → Y n) → (λ (_ : B) → ptZ) ≡ (λ _ → ptZ)
      loop t = funExt λ x → EM→ΩEM+1 n (t x)

      shift : (triple (suc n) ptZ ≡ triple (suc n) ptZ) → ptZ ≡ ptZ
      shift = transport (λ i → triple-zero n i ≡ triple-zero n i)

      read : {B : Type₀} → ((λ (_ : B) → triple (suc n) ptZ) ≡ (λ _ → triple (suc n) ptZ)) → B → Y n
      read u x = Iso.inv (Iso-EM-ΩEM+1 {G = A} n) (shift (funExt⁻ u x))

      readback : {B : Type₀} (t : B → Y n) → read (cong D (loop t)) ≡ triple n ∘ t
      readback t = funExt λ x → cong (Iso.inv e) (fromPathP (triple-loop n (t x))) ∙ Iso.ret e _
        where e = Iso-EM-ΩEM+1 {G = A} n

    module Along {U V X : Type₀} (h : U → V) (c : isConnected 3 V)
      (k : (v : V) → X → fiber h v → Z) (ax : isOfHLevel (suc (suc (suc n))) X)
      (t : X → X) (nat : (v : V) (x : X) → k v (t x) ≡ D (k v x)) where
      private
        B : V → Type₀
        B v = fiber h v → Z
        s = sections k
        a = Iso.fun (assemble {Y = Z} h)

      compare : (V → X) → U → Z
      compare = a ∘ s

      module Test (e : Loops compare) (ann : Kills compare (t ∘_)) where
        private
          local : Loops s
          local u = lCancelIsEquiv (cong a) (cong s) (e u)
            (iso→isEmbedding (assemble {Y = Z} h) _ _)
          module Q = Over (suc n) B c ax (λ _ → isOfHLevelΠ _ (λ _ → hLevelEM A (suc n)))
            k local t (λ _ → D) nat (λ u v p → ann u v (cong a p))

        abstract
          descend : (v : V) (x : X) → k v x ≡ (λ _ → ptZ)
            → {J : Type₀} (j : J → fiber h v)
            → isEmbedding (pull j Z ∘ k v) → Kills (pull j (Y n)) (triple n ∘_)
          descend v x w j m f g p = T.map (λ q → sym (readback f) ∙ cong read q ∙ readback g)
            (subst Goal w (Q.reduce v x (pull j Z) m) (loop f) (loop g)
              (cong (λ u → cong D (loop u)) p))
            where
            Goal : (fiber h v → Z) → Type₀
            Goal b = (u l : b ≡ b) → cong (pull j Z ∘ D) u ≡ cong (pull j Z ∘ D) l →
              T.∥ cong D u ≡ cong D l ∥₁

    private
      dependent : {U V : Type₀} (f : U → V) (P : V → Type₀) →
        ((v : V) → P v) → ((u : U) → P (f u))
      dependent f P s u = s (f u)

    abstract
      loops : {U V : Type₀} (f : U → V) → isEquiv (pull f (Y n)) → Loops (pull f Z)
      loops {U} {V} f e g = isoToIsEquiv (compIso start (compIso middle end))
        where
        r : (V → Z) → U → Z
        r = pull f Z
        P : V → Type₀
        P y = g y ≡ g y
        move : (λ (_ : V) → Y n) ≡ P
        move = funExt λ y → isoToPath (Iso-EM-ΩEM+1 {G = A} n)
          ∙ cong (λ W → typ (Ω W)) (isHomogeneousEM {G = A} (suc n) (g y))
        start : Iso (g ≡ g) ((y : V) → P y)
        start = iso funExt⁻ funExt (λ _ → refl) (λ _ → refl)
        middle : Iso ((y : V) → P y) ((x : U) → P (f x))
        middle = equivToIso (dependent f P , subst (λ Q → isEquiv (dependent f Q)) move e)
        end : Iso ((x : U) → P (f x)) (r g ≡ r g)
        end = iso funExt funExt⁻ (λ _ → refl) (λ _ → refl)

      fibre : {U V : Type₀} (f : U → V) → isConnected 3 V →
        isEquiv (pull f (Y n)) → Kills (pull f Z) D →
        (v : V) (x : fiber f v) → Bound (fiber f v , x)
      fibre f c e ann v x g l p = Q.descend v ptZ refl (λ (_ : Unit) → x)
        (isEquiv→isEmbedding (isoToIsEquiv unit)) g l (funExt (λ _ → p))
        where
        module R = Along f c (λ w → constant (fiber f w) Z) (hLevelEM A (suc n))
          (triple (suc n)) (λ _ _ → refl)
        module Q = R.Test (loops f e) ann
        unit : Iso Z (Unit → Z)
        unit = iso (constant Unit _) (λ u → u tt) (λ _ → refl) (λ _ → refl)

      loop-space : (X : Pointed₀) → isConnected 3 (typ X) → Acyclic (typ X) A n
        → Kills (λ (s : typ X → Z) → s (pt X)) D → Bound (Ω X)
      loop-space X c ac ann u v p = T.map (cong (_∘ (tt ,_)))
        (fibre base c e (λ g l q → ann g l (funExt⁻ q tt)) _ (tt , refl) (u ∘ snd) (v ∘ snd) p)
        where
        base : Unit → typ X
        base _ = pt X
        unit : Iso (Y n) (Unit → Y n)
        unit = iso (constant Unit _) (λ t → t tt) (λ _ → refl) (λ _ → refl)
        e : isEquiv (pull base (Y n))
        e = rCancelIsEquiv (pull base (Y n)) (constant (typ X) (Y n)) (isoToIsEquiv unit) ac
