{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module CyclicRestriction where

-- A change of coefficients which kills a section can also be chosen
-- to kill a class on a fibre, or a class on a loop space.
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
open import TorsionSections using (Loops)
open import CyclicSections using (Equalized; Kills; module Over)
open import Cubical.Algebra.AbGroup.Base using (AbGroupHom)
open import Cubical.Homotopy.EilenbergMacLane.Properties
  using (inducedFun-EM; inducedFun-EM0ₖ; EMFun-EM→ΩEM+1)
import TorsionRestriction

module On (A : AbGroup ℓ-zero) (I : Type₀) (B : I → AbGroup ℓ-zero)
  (q : (i : I) → AbGroupHom A (B i)) where
  Y = EM A
  zero' = 0ₖ {G = A}
  act : (i : I) (m : ℕ) → Y m → EM (B i) m
  act i = inducedFun-EM (q i)

  module At (n : ℕ) where
    Z = Y (suc n)
    Z' : I → Type₀
    Z' i = EM (B i) (suc n)
    ptZ = zero' (suc n)
    D : {W : Type₀} (i : I) → (W → Z) → W → Z' i
    D i f x = act i (suc n) (f x)

    Bound : (X : Pointed₀) → Type₀
    Bound X = Kills (λ (s : typ X → Y n) → s (pt X)) (λ i → act i n ∘_)

    private
      loop : {W : Type₀} → (W → Y n) → (λ (_ : W) → ptZ) ≡ (λ _ → ptZ)
      loop t = funExt λ x → EM→ΩEM+1 n (t x)

      module Read (i : I) where
        map = act i (suc n)
        e = Iso-EM-ΩEM+1 {G = B i} n
        shift : (map ptZ ≡ map ptZ) → 0ₖ {G = B i} (suc n) ≡ 0ₖ {G = B i} (suc n)
        shift = transport (λ j → inducedFun-EM0ₖ {ϕ = q i} (suc n) j ≡ inducedFun-EM0ₖ {ϕ = q i} (suc n) j)

        read : {W : Type₀} → ((λ (_ : W) → map ptZ) ≡ (λ _ → map ptZ)) → W → EM (B i) n
        read u x = Iso.inv e (shift (funExt⁻ u x))

        readback : {W : Type₀} (t : W → Y n) → read (cong (D i) (loop t)) ≡ act i n ∘ t
        readback t = funExt λ x → cong (Iso.inv e)
          (fromPathP (λ j → EMFun-EM→ΩEM+1 {ϕ = q i} n (t x) (~ j))) ∙ Iso.ret e _

    module Along {U V X : Type₀} (h : U → V) (c : isConnected 3 V)
      (k : (v : V) → X → fiber h v → Z) (ax : isOfHLevel (suc (suc (suc n))) X)
      (X' : I → Type₀) (k' : (i : I) (v : V) → X' i → fiber h v → Z' i)
      (t : (i : I) → X → X' i) (nat : (i : I) (v : V) (x : X) → k' i v (t i x) ≡ D i (k v x)) where
      private
        W : V → Type₀
        W v = fiber h v → Z
        s = sections k
        a = Iso.fun (assemble {Y = Z} h)

      compare : (V → X) → U → Z
      compare = a ∘ s

      compare' : (i : I) → (V → X' i) → U → Z' i
      compare' i = Iso.fun (assemble h) ∘ sections (k' i)

      module Test (e : Loops compare) (e' : (i : I) → Loops (compare' i))
        (ann : Kills compare (λ i → t i ∘_)) where
        private
          local : Loops s
          local u = lCancelIsEquiv (cong a) (cong s) (e u)
            (iso→isEmbedding (assemble {Y = Z} h) _ _)
          local' : (i : I) → Loops (sections (k' i))
          local' i u = lCancelIsEquiv (cong (Iso.fun (assemble {Y = Z' i} h)))
            (cong (sections (k' i))) (e' i u) (iso→isEmbedding (assemble {Y = Z' i} h) _ _)
          module Q = Over (suc n) W c ax (λ _ → isOfHLevelΠ _ (λ _ → hLevelEM A (suc n)))
            k local I X' (λ i v → fiber h v → Z' i) k' local' t (λ i _ → D i)
            nat (λ u v p → ann u v (cong a p))

        abstract
          descend : (v : V) (x : X) → k v x ≡ (λ _ → ptZ)
            → {J : Type₀} (j : J → fiber h v)
            → ((i : I) → isEmbedding (pull j (Z' i) ∘ k' i v))
            → Kills (pull j (Y n)) (λ i → act i n ∘_)
          descend v x w j m f g p = T.map (λ { (i , r) → i ,
            (sym (Read.readback i f) ∙ cong (Read.read i) r ∙ Read.readback i g) })
            (subst Goal w (Q.reduce v x (λ i → pull j (Z' i)) m) (loop f) (loop g)
              (λ i → cong (λ u → cong (D i) (loop u)) p))
            where
            Goal : (fiber h v → Z) → Type₀
            Goal b = (u l : b ≡ b) → ((i : I) → cong (pull j (Z' i) ∘ D i) u ≡ cong (pull j (Z' i) ∘ D i) l)
              → Equalized (λ i → cong (D i)) u l

    abstract
      fibre : {U V : Type₀} (f : U → V) → isConnected 3 V →
        ((C : AbGroup ℓ-zero) → isEquiv (pull f (EM C n))) → Kills (pull f Z) D →
        (v : V) (x : fiber f v) → Bound (fiber f v , x)
      fibre f c e ann v x g l p = Q.descend v ptZ refl (λ (_ : Unit) → x)
        (λ i → isEquiv→isEmbedding (isoToIsEquiv (unit i))) g l (funExt (λ _ → p))
        where
        module R = Along f c (λ w → constant (fiber f w) Z) (hLevelEM A (suc n))
          Z' (λ i w → constant (fiber f w) (Z' i)) (λ i → act i (suc n)) (λ _ _ _ → refl)
        open TorsionRestriction.On.At using (loops)
        module Q = R.Test (loops A n f (e A)) (λ i → loops (B i) n f (e (B i))) ann
        unit : (i : I) → Iso (Z' i) (Unit → Z' i)
        unit i = iso (constant Unit _) (λ u → u tt) (λ _ → refl) (λ _ → refl)

      loop-space : (X : Pointed₀) → isConnected 3 (typ X) → ((C : AbGroup ℓ-zero) → Acyclic (typ X) C n)
        → Kills (λ (s : typ X → Z) → s (pt X)) D → Bound (Ω X)
      loop-space X c ac ann u v p = T.map (λ { (i , r) → i , cong (_∘ (tt ,_)) r })
        (fibre base c e (λ g l q → ann g l (funExt⁻ q tt)) _ (tt , refl) (u ∘ snd) (v ∘ snd) p)
        where
        base : Unit → typ X
        base _ = pt X
        unit : (C : AbGroup ℓ-zero) → Iso (EM C n) (Unit → EM C n)
        unit C = iso (constant Unit _) (λ t → t tt) (λ _ → refl) (λ _ → refl)
        e : (C : AbGroup ℓ-zero) → isEquiv (pull base (EM C n))
        e C = rCancelIsEquiv (pull base (EM C n)) (constant (typ X) (EM C n)) (isoToIsEquiv (unit C)) (ac C)
