{-# OPTIONS --safe --cubical --guardedness #-}
module SuspensionRestriction where

-- Compare mapping types by extending the function on any pointed
-- space along suspension. No choice of a splitting of the fibre.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Equiv
open import Cubical.Foundations.Isomorphism
open import Cubical.Foundations.Function using (idfun; _∘_)
open import Cubical.Foundations.GroupoidLaws using (rUnit; assoc; lCancel; cong-∙)
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.HLevels using (isOfHLevelΠ)
open import Cubical.Functions.Embedding
open import Cubical.Data.Nat using (ℕ; suc)
open import Cubical.Algebra.AbGroup.Base using (AbGroup)
open import Cubical.HITs.Susp using (Susp; Susp∙; north; south; merid; toSusp)
open import Cubical.Homotopy.Loopspace using (Ω)
open import Cubical.Homotopy.Connected using (isConnected)
open import Cubical.Homotopy.EilenbergMacLane.Base using (EM; EM∙; hLevelEM; 0ₖ)
open import Cubical.Homotopy.EilenbergMacLane.Properties using (Iso-EM-ΩEM+1; isHomogeneousEM)
open import FibreCohomology using (pull; assemble)
open import FibrewiseEmbedding using (descend; sections)

module On (X : Pointed₀) (V : Type₀) (connected : isConnected 3 V) where
  U = typ (Ω (Susp∙ (typ X)))

  module Extend (A : AbGroup ℓ-zero) (n : ℕ) where
    Y = EM A n
    private
      e = Iso-EM-ΩEM+1 {G = A} n

    read : (typ X → Y) → Susp (typ X) → EM A (suc n)
    read f north = 0ₖ {G = A} (suc n)
    read f south = 0ₖ {G = A} (suc n)
    read f (merid x i) = Iso.fun e (f x) i

    extend : (typ X → Y) → U → Y
    extend f w = Iso.inv e (cong (read f) w ∙ Iso.fun e (f (pt X)))

    letter : (f : typ X → Y) (x : typ X) → extend f (toSusp X x) ≡ f x
    letter f x = cong (Iso.inv e)
      (cong (_∙ b) (cong-∙ (read f) (merid x) (sym (merid (pt X))))
        ∙ sym (assoc a (sym b) b) ∙ cong (a ∙_) (lCancel b) ∙ sym (rUnit a))
      ∙ Iso.ret e (f x)
      where
      a = Iso.fun e (f x)
      b = Iso.fun e (f (pt X))

    compare : (h : U → V) → (V → typ X → Y) → U → Y
    compare h t w = extend (t (h w)) w

    -- A global embedding implies a fibrewise embedding, even though
    -- arbitrary functions on the homotopy fibre need not extend.
    local : (h : U → V) → isEmbedding (compare h) → (v : V)
      → isEmbedding (λ (f : typ X → Y) (z : fiber h v) → extend f (fst z))
    local h test = descend (suc n) {X = V} {A = typ X → Y} {B = D}
      connected
      (isOfHLevelΠ (suc (suc n)) (λ _ → hLevelEM A n))
      (λ v → isOfHLevelΠ (suc (suc n)) (λ _ → hLevelEM A n))
      k (lCancelEmbedding (Iso.fun iso₁) (sections k) test (iso→isEmbedding iso₁))
      where
      D = λ v → fiber h v → Y
      k : (v : V) → (typ X → Y) → D v
      k v f z = extend f (fst z)
      iso₁ = assemble {Y = Y} h

  private
    -- A retraction of an embedding induces an equivalence on loops
    -- at each point of the image.
    retract-loop : {X Y : Type₀} (i : X → Y) (r : Y → X)
      → isEmbedding i → ((x : X) → r (i x) ≡ x)
      → (x : X) → isEquiv (cong {x = i x} {y = i x} r)
    retract-loop i r e p x = rCancelIsEquiv (cong r) (cong i)
      (isEquiv→isEmbedding (subst isEquiv (sym (funExt p)) (snd (idEquiv _))) x x)
      (e x x)

    dependent : {X Y : Type₀} (j : X → Y) (P : Y → Type₀)
      → ((y : Y) → P y) → ((x : X) → P (j x))
    dependent j P s x = s (j x)

  restriction : (h : U → V) (v : V) (j : typ X → fiber h v)
    → ((x : typ X) → fst (j x) ≡ toSusp X x)
    → (A : AbGroup ℓ-zero) (n : ℕ) → isEmbedding (Extend.compare A (suc n) h)
    → isEquiv (pull j (EM A n))
  restriction h v j triangle A n test = subst (λ Z → isEquiv (pull j Z))
    (sym (isoToPath (Iso-EM-ΩEM+1 {G = A} n)))
    (subst (λ P → isEquiv (dependent j P)) (sym move) loop-equivalence)
    where
    module E = Extend A (suc n)
    i : (typ X → E.Y) → fiber h v → E.Y
    i f z = E.extend f (fst z)
    r = pull j E.Y
    law : (f : typ X → E.Y) → r (i f) ≡ f
    law f = funExt λ x → cong (E.extend f) (triangle x) ∙ E.letter f x
    base = i (λ _ → 0ₖ {G = A} (suc n))
    move : (λ (_ : fiber h v) → typ (Ω (EM∙ A (suc n)))) ≡ (λ z → base z ≡ base z)
    move = funExt λ z → cong (λ X → typ (Ω X)) (isHomogeneousEM {G = A} (suc n) (base z))
    loop-equivalence : isEquiv (dependent j (λ z → base z ≡ base z))
    loop-equivalence = isoToIsEquiv (compIso start (compIso middle end))
      where
      start : Iso ((z : fiber h v) → base z ≡ base z) (base ≡ base)
      start = iso funExt funExt⁻ (λ _ → refl) (λ _ → refl)
      middle : Iso (base ≡ base) (r base ≡ r base)
      middle = equivToIso (cong r , retract-loop i r (E.local h test v) law
        (λ _ → 0ₖ {G = A} (suc n)))
      end : Iso (r base ≡ r base) ((x : typ X) → base (j x) ≡ base (j x))
      end = iso funExt⁻ funExt (λ _ → refl) (λ _ → refl)
