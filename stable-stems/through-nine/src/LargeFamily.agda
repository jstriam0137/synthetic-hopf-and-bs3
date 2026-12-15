{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module LargeFamily where

open import Cubical.Foundations.Prelude hiding (Cube; lower)
open import Cubical.Foundations.Function using (_∘_)
open import Cubical.Foundations.Equiv using (_≃_; isEquiv; isPropIsEquiv)
open import Cubical.Foundations.Isomorphism using (Iso)
open import Cubical.Functions.Embedding using (_↪_; injEmbedding; isEmbedding→Inj)
open import Cubical.Functions.Surjection using (isEmbedding×isSurjection→isEquiv)
open import Cubical.Data.Nat using (ℕ; zero; suc; _+_; +-suc; injSuc; znots)
open import Cubical.Data.Fin.Base using (Fin; fsuc; fzero; fone)
open import Cubical.Data.Fin.Properties using (fsuc-inj; discreteFin; Iso-Fin×Fin-Fin·)
open import Cubical.Data.Sum.Base as Sum using (_⊎_; inl; inr)
open import Cubical.Data.Sigma using (_×_; ≡-×)
import Cubical.Data.Empty as Empty
open import Cubical.Relation.Nullary using (¬_; yes; no)
import Cubical.HITs.PropositionalTruncation as PT
open import Cubical.Algebra.Group.Base using (Group₀; GroupStr)
open import Cubical.Algebra.Group.DirProd using (DirProd)
open import Cubical.Algebra.Group.Instances.IntMod using (ℤGroup/_)
open import Cubical.Algebra.Group.Morphisms using (GroupHom; GroupEquiv; isMono; isInKer; IsGroupHom)
open import Cubical.Algebra.Group.MorphismProperties using
  (makeIsGroupHom; invGroupEquiv; isInjective→isMono; compGroupHom)
open import Cubical.Algebra.Group.Properties using (module GroupTheory)
open import StemThree.FiniteFamilyBound using (Bound; finite-choice)
open import StemThree.BoundExhaustion using (finite-equivalence; exhausts)
open import SplitKernel using (Cube; code; C₂)

-- A binary pigeonhole argument. A choice records the indices themselves,
-- so no decidability of equality in either group is needed.
private
  record Selection {k : ℕ} (c : Fin k → Fin 2) (b : Fin 2) (m : ℕ) : Type₀ where
    constructor select
    field
      index : Fin m → Fin k
      inject : {i j : Fin m} → index i ≡ index j → i ≡ j
      color : (i : Fin m) → c (index i) ≡ b

  skip : {k m : ℕ} {b : Fin 2} (c : Fin (suc k) → Fin 2) →
    Selection (c ∘ fsuc) b m → Selection c b m
  skip c (select s inj same) = select (fsuc ∘ s) (λ p → inj (fsuc-inj p)) same

  take : {k m : ℕ} {b : Fin 2} (c : Fin (suc k) → Fin 2) →
    c fzero ≡ b → Selection (c ∘ fsuc) b m → Selection c b (suc m)
  take {k} {m} {b} c p (select s inj same) = select extend cancel constant
    where
    extend : Fin (suc m) → Fin (suc k)
    extend (zero , _) = fzero
    extend (suc i , q) = fsuc (s (i , q))
    cancel : {i j : Fin (suc m)} → extend i ≡ extend j → i ≡ j
    cancel {zero , _} {zero , _} e = refl
    cancel {zero , _} {suc j , _} e = Empty.rec (znots (cong fst e))
    cancel {suc i , _} {zero , _} e = Empty.rec (znots (cong fst (sym e)))
    cancel {suc i , q} {suc j , r} e = cong fsuc (inj {i , q} {j , r} (fsuc-inj e))
    constant : (i : Fin (suc m)) → c (extend i) ≡ b
    constant (zero , _) = p
    constant (suc i , q) = same (i , q)

  two : (b : Fin 2) → (b ≡ fzero) ⊎ (b ≡ fone)
  two (zero , _) = inl refl
  two (1 , _) = inr refl
  two (suc (suc _) , p) = Empty.rec p

  choose : (k m n : ℕ) → k ≡ m + n → (c : Fin k → Fin 2) →
    Selection c fzero m ⊎ Selection c fone n
  choose k zero n p c = inl (select (λ ()) (λ { {()} }) (λ ()))
  choose k (suc m) zero p c = inr (select (λ ()) (λ { {()} }) (λ ()))
  choose zero (suc m) (suc n) p c = Empty.rec (znots p)
  choose (suc k) (suc m) (suc n) p c with two (c fzero)
  ... | inl e = Sum.map (take c e) (skip c)
    (choose k m (suc n) (injSuc p) (c ∘ fsuc))
  ... | inr e = Sum.map (skip c) (take c e)
    (choose k (suc m) n (injSuc (p ∙ +-suc (suc m) n)) (c ∘ fsuc))

  pairs : Iso (Fin 4 × Fin 12) (Fin 48)
  pairs = Iso-Fin×Fin-Fin·

-- Lift the marked cube, then take four preimages carrying the same
-- label. They represent different cosets of the kernel of f.
module _ {A G : Group₀} (f : GroupHom A G) (value : Fin 2 → fst A → fst G)
  (onto : (g : fst G) → PT.∥ Σ[ b ∈ Fin 2 ] Σ[ a ∈ fst A ] value b a ≡ g ∥₁)
  (compatible : (b : Fin 2) (x y : fst A) → fst f x ≡ fst f y → value b x ≡ value b y)
  (hom : GroupHom Cube G) (mono : isMono hom)
  (w : Fin 12 → fst A) (distinct : {i j : Fin 12} → w i ≡ w j → i ≡ j)
  (killed : (i : Fin 12) → isInKer f (w i)) where
  private
    module U = GroupStr (snd A)
    module V = GroupStr (snd G)
    mark = fst hom ∘ Iso.inv code
    Family = (i : Fin 8) → Σ[ b ∈ Fin 2 ] Σ[ a ∈ fst A ] value b a ≡ mark i

    module Lifted (t : Family) where
      c = fst ∘ t
      entries : {b : Fin 2} → Selection c b 4 → Fin 48 ↪ fst A
      entries {b} (select s inj same) = send ∘ Iso.inv pairs , injEmbedding U.is-set cancel
        where
        x : Fin 4 → fst A
        x i = fst (snd (t (s i)))

        computes : (i : Fin 4) → value b (x i) ≡ mark (s i)
        computes i = cong (λ z → value z (x i)) (sym (same i)) ∙ snd (snd (t (s i)))

        separates : (i j : Fin 4) → fst f (x i) ≡ fst f (x j) → i ≡ j
        separates i j p = inj (sym (Iso.sec code (s i))
          ∙ cong (Iso.fun code) (mono {Iso.inv code (s i)} {Iso.inv code (s j)}
            (sym (computes i) ∙ compatible b (x i) (x j) p ∙ computes j))
          ∙ Iso.sec code (s j))

        send : Fin 4 × Fin 12 → fst A
        send (i , u) = x i U.· w u

        image : (i : Fin 4) (u : Fin 12) → fst f (send (i , u)) ≡ fst f (x i)
        image i u = IsGroupHom.pres· (snd f) (x i) (w u)
          ∙ cong (fst f (x i) V.·_) (killed u) ∙ V.·IdR _

        faithful : (a b : Fin 4 × Fin 12) → send a ≡ send b → a ≡ b
        faithful (i , u) (j , v) p = ≡-× eq
          (distinct (GroupTheory.·CancelL A (x i)
            (p ∙ cong (λ k → x k U.· w v) (sym eq))))
          where eq = separates i j (sym (image i u) ∙ cong (fst f) p ∙ image j v)

        cancel : {i j : Fin 48} → send (Iso.inv pairs i) ≡ send (Iso.inv pairs j) → i ≡ j
        cancel {i} {j} p = sym (Iso.sec pairs i)
          ∙ cong (Iso.fun pairs) (faithful (Iso.inv pairs i) (Iso.inv pairs j) p)
          ∙ Iso.sec pairs j

      result : Fin 48 ↪ fst A
      result = Sum.rec entries entries (choose 8 4 4 refl c)

  abstract
    lower : PT.∥ Fin 48 ↪ fst A ∥₁
    lower = PT.map Lifted.result (finite-choice (onto ∘ mark))

abstract
  exhaust : {m : ℕ} {X : Type₀} → isSet X → PT.∥ Fin m ↪ X ∥₁ → Bound m X → PT.∥ Fin m ≃ X ∥₁
  exhaust set family bound = PT.map (λ { (f , e) →
    f , finite-equivalence set bound f (λ {i} {j} → isEmbedding→Inj e i j) }) family

private
  D = DirProd (ℤGroup/ 24) C₂
  module V = GroupStr (snd Cube)
  module W = GroupStr (snd C₂)

  -- Select the first coordinate detecting a given nonzero point.
  detect : (v : fst Cube) → ¬ (v ≡ V.1g) →
    Σ[ d ∈ GroupHom Cube C₂ ] ¬ (fst d v ≡ W.1g)
  detect (a , b , c) nz with discreteFin {2} a W.1g
  ... | no u = (fst , makeIsGroupHom (λ _ _ → refl)) , u
  ... | yes p with discreteFin {2} b W.1g
  ...   | no u = (fst ∘ snd , makeIsGroupHom (λ _ _ → refl)) , u
  ...   | yes q = (snd ∘ snd , makeIsGroupHom (λ _ _ → refl)) ,
    λ r → nz (≡-× p (≡-× q r))

  small : Bound 48 (fst D)
  small _ g = PT.∣ Iso.fun chart ∘ g , (λ i j p → sym (Iso.ret chart (g i))
    ∙ cong (Iso.inv chart) p ∙ Iso.ret chart (g j)) ∣₁
    where chart = Iso-Fin×Fin-Fin· {24} {2}

  -- An injection into the product exhausts it as soon as the source
  -- contains a family of 48 distinct elements.
  complete : {A : Group₀} (j : GroupHom A D) → isMono j →
    (Fin 48 ↪ fst A) → isEquiv (fst j)
  complete j mono (g , e) = isEmbedding×isSurjection→isEquiv
    (injEmbedding (GroupStr.is-set (snd D)) mono , λ u →
      PT.map (λ { (i , p) → g i , p }) (exhausts small (fst j ∘ g)
        (λ {i} {k} p → isEmbedding→Inj e i k (mono {g i} {g k} p)) u))

-- A second coordinate distinguishing the only possible nonzero kernel
-- element turns the order-24 projection into a full product chart.
module _ {A : Group₀} (many : PT.∥ Fin 48 ↪ fst A ∥₁)
  (p : GroupHom A (ℤGroup/ 24)) (h : GroupHom A Cube) (z : fst A)
  (nz : ¬ (fst h z ≡ GroupStr.1g (snd Cube)))
  (kernel : (x : fst A) → isInKer p x → PT.∥ (x ≡ GroupStr.1g (snd A)) ⊎ (x ≡ z) ∥₁) where
  private
    module U = GroupStr (snd A)
    test = detect (fst h z) nz
    q = compGroupHom h (fst test)
    pair : GroupHom A D
    fst pair x = fst p x , fst q x
    snd pair = makeIsGroupHom λ x y → ≡-× (IsGroupHom.pres· (snd p) x y)
      (IsGroupHom.pres· (snd q) x y)

    inject : isMono pair
    inject = isInjective→isMono pair λ x e → PT.rec (U.is-set _ _)
      (Sum.rec (λ r → r) (λ r → Empty.rec (snd test (cong (fst q) (sym r) ∙ cong snd e))))
      (kernel x (cong fst e))

  abstract
    classify : GroupEquiv (DirProd (ℤGroup/ 24) C₂) A
    classify = invGroupEquiv ((fst pair , PT.rec (isPropIsEquiv (fst pair))
      (complete pair inject) many) , snd pair)
