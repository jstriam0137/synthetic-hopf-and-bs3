{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module JoinInterchange where

-- Compare composites from two ways round a square. Each edge has
-- its own sphere coordinates. Only the overall sign is undetermined.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Function using (_∘_; idfun)
open import Cubical.Foundations.Equiv
open import Cubical.Foundations.Pointed using (_→∙_; _∘∙_)
open import Cubical.Data.Bool.Base using (Bool; true; false)
open import Cubical.Data.Nat.Base using (ℕ; suc; zero; _+_)
open import Cubical.Data.Sum.Base using (_⊎_; inl; inr)
open import Cubical.HITs.Sn using (S₊; S₊∙; invSphere; invSphere²; invSphere'≡)
open import Cubical.HITs.Susp using (north; south; merid; suspFun; suspFun∙)
open import Cubical.HITs.SetTruncation using (∣_∣₂)
import Cubical.HITs.PropositionalTruncation as T
import Cubical.HITs.Join as J
open import Cubical.Algebra.Group.Base using (GroupStr)
open import Cubical.Algebra.Group.Morphisms using (IsGroupHom)
open import Cubical.Homotopy.Group.Base using (π'Gr; -Π)
open import SphereChartSign using (act; module On)
open import JoinCompositionClass using (mark-path)
open import StemSeven.JamesJoin using (chart; left; natural; natural-left; up)

private
  dim : ℕ → ℕ
  dim n = suc (suc n)
  S : ℕ → Type₀
  S n = S₊ (dim n)

  infixl 30 _⊕_
  _⊕_ : Bool → Bool → Bool
  false ⊕ b = b
  true ⊕ false = true
  true ⊕ true = false

  add : (n : ℕ) (b c : Bool) (x : S₊ n) →
    act n b (act n c x) ≡ act n (b ⊕ c) x
  add n false c x = refl
  add n true false x = refl
  add n true true x = invSphere² n x

  cancel : (n : ℕ) (b : Bool) (x : S₊ n) → act n b (act n b x) ≡ x
  cancel n false x = refl
  cancel n true x = invSphere² n x

  abstract
    change : {X : Type₀} (n : ℕ) (e d : X ≃ S n) →
      T.∥ Σ[ b ∈ Bool ] ((x : X) → fst e x ≡ act (dim n) b (fst d x)) ∥₁
    change n e d = T.map (λ { (b , p) → b , λ x →
      cong (fst e) (sym (retEq d x)) ∙ funExt⁻ p (fst d x) })
      (On.sign n (compEquiv (invEquiv d) e))

-- Maps respecting reflection include all ordinary suspensions.
Compatible : (m n : ℕ) (f : S m → S n) → Type₀
Compatible m n f = (b : Bool) (x : S m) → act (dim n) b (f x) ≡ f (act (dim m) b x)

suspended : (m n : ℕ) (f : S₊ (suc m) → S₊ (suc n)) → Compatible m n (suspFun f)
suspended m n f false x = refl
suspended m n f true north = refl
suspended m n f true south = refl
suspended m n f true (merid a i) = refl

-- One side of a diagram consists of two maps with compatible sphere
-- representatives. Intermediate charts are allowed to disagree.
module Side {X Y Z : Type₀} (m n k : ℕ) (F : X → Y) (G : Y → Z)
  (f : S m → S n) (g : S n → S k) (cf : Compatible m n f) (cg : Compatible n k g)
  (e : X ≃ S m) (d : Y ≃ S n) (d' : Y ≃ S n) (c : Z ≃ S k)
  (p : (x : X) → fst d (F x) ≡ f (fst e x))
  (q : (y : Y) → fst c (G y) ≡ g (fst d' y)) where
  abstract
    read : (u : X ≃ S m) (v : Z ≃ S k) →
      T.∥ Σ[ b ∈ Bool ] ((x : X) → fst v (G (F x)) ≡ g (f (act (dim m) b (fst u x)))) ∥₁
    read u v = T.rec3 T.squash₁ (λ { (a , r) (b , s) (h , t) →
      T.∣ a ⊕ b ⊕ h , (λ x → r _ ∙ cong (act (dim k) a) (q _)
        ∙ cg a _ ∙ cong g (cong (act (dim n) a) (s _)
          ∙ add (dim n) a b _ ∙ cong (act (dim n) (a ⊕ b)) (p x)
          ∙ cf (a ⊕ b) _ ∙ cong f (cong (act (dim m) (a ⊕ b)) (t x)
            ∙ add (dim m) (a ⊕ b) h _))) ∣₁ })
      (change k v c) (change n d' d) (change m e u)

module Compare {X Z : Type₀} (m n : ℕ) (F G : X → Z) (u : X ≃ S m) (v : Z ≃ S (suc n))
  (f g : S₊∙ (dim m) →∙ S₊∙ (dim (suc n))) where
  private
    module A = GroupStr (snd (π'Gr (suc m) (S₊∙ (dim (suc n)))))
    reflects : fst (-Π g) ≡ fst g ∘ invSphere
    reflects = funExt (λ { north → refl ; south → refl ; (merid a i) → refl })
      ∙ funExt (λ x → cong (fst g) (invSphere'≡ x))

  abstract
    compare : ((x : X) → F x ≡ G x) →
      T.∥ Σ[ a ∈ Bool ] ((x : X) → fst v (F x) ≡ fst f (act (dim m) a (fst u x))) ∥₁ →
      T.∥ Σ[ b ∈ Bool ] ((x : X) → fst v (G x) ≡ fst g (act (dim m) b (fst u x))) ∥₁ →
      T.∥ (∣ f ∣₂ ≡ ∣ g ∣₂) ⊎ (∣ f ∣₂ ≡ A.inv ∣ g ∣₂) ∥₁
    compare same = T.map2 λ { (a , p) (b , q) → signs (b ⊕ a) (funExt λ y →
      let z = invEq u (act (dim m) a y) in
      cong (fst f) (sym (cong (act (dim m) a) (secEq u _) ∙ cancel (dim m) a y))
      ∙ sym (p z) ∙ cong (fst v) (same z) ∙ q z
      ∙ cong (fst g) (cong (act (dim m) b) (secEq u _) ∙ add (dim m) b a y)) }
      where
      signs : (b : Bool) → fst f ≡ fst g ∘ act (dim m) b →
        (∣ f ∣₂ ≡ ∣ g ∣₂) ⊎ (∣ f ∣₂ ≡ A.inv ∣ g ∣₂)
      signs false e = inl (mark-path m n f g e)
      signs true e = inr (mark-path m n f (-Π g) (e ∙ sym reflects))

open import SuspensionComposition using (raise; module Along) renaming (S to Sphere)
open import SuspendedClasses using (normalize)

abstract
  normalize-many : (n m k : ℕ) (f : Sphere n →∙ Sphere m) →
    Along.ordinary n m k f ≡ raise n m k f
  normalize-many n m zero f = refl
  normalize-many n m (suc k) f = cong (λ z → suspFun∙ (fst z)) (normalize-many n m k f)
    ∙ normalize (k + n) (raise n m k f)

-- Both orders of a mixed quaternionic and octonionic product, one
-- suspension into the stable range. No Hopf hypothesis on either map.
module Mixed (f : S₊∙ 7 →∙ S₊∙ 4) (g : S₊∙ 15 →∙ S₊∙ 8) where
  private
    F = J.join→ (fst f) (idfun (S₊ 15))
    G = J.join→ (idfun (S₊ 4)) (fst g)
    H = J.join→ (idfun (S₊ 7)) (fst g)
    K = J.join→ (fst f) (idfun (S₊ 8))
    square : (x : J.join (S₊ 7) (S₊ 15)) → G (F x) ≡ K (H x)
    square (J.inl x) = refl
    square (J.inr y) = refl
    square (J.push x y i) = refl

    u = chart 15 (S₊ 7)
    v = left 4 (S₊ 8)
    a = Along.ordinary 6 3 16 f
    b = Along.ordinary 14 7 5 g
    c = Along.ordinary 14 7 8 g
    d = Along.ordinary 6 3 9 f

    module First = Side 21 18 11 F G (fst a) (fst b)
      (suspended 21 18 (up 15 (fst f))) (suspended 18 11 (up 4 (fst g)))
      u (chart 15 (S₊ 4)) (left 4 (S₊ 15)) v (natural 15 (fst f)) (natural-left 4 (fst g))
    module Second = Side 21 14 11 H K (fst c) (fst d)
      (suspended 21 14 (up 7 (fst g))) (suspended 14 11 (up 8 (fst f)))
      (left 7 (S₊ 15)) (left 7 (S₊ 8)) (chart 8 (S₊ 7)) (chart 8 (S₊ 4))
      (natural-left 7 (fst g)) (natural 8 (fst f))
    module Check = Compare 21 10 (G ∘ F) (K ∘ H) u v (b ∘∙ a) (d ∘∙ c)
    module A = GroupStr (snd (π'Gr 22 (S₊∙ 13)))

  x = ∣ raise 14 7 5 g ∘∙ raise 6 3 16 f ∣₂
  y = ∣ raise 6 3 9 f ∘∙ raise 14 7 8 g ∣₂

  abstract
    interchange : T.∥ (x ≡ y) ⊎ (x ≡ A.inv y) ∥₁
    interchange = T.map (λ { (inl p) → inl (sym l ∙ p ∙ r) ; (inr p) → inr (sym l ∙ p ∙ cong A.inv r) })
      (Check.compare square (First.read u v) (Second.read u v))
      where
      l : ∣ b ∘∙ a ∣₂ ≡ x
      l = cong ∣_∣₂ (cong₂ _∘∙_ (normalize-many 14 7 5 g) (normalize-many 6 3 16 f))
      r : ∣ d ∘∙ c ∣₂ ≡ y
      r = cong ∣_∣₂ (cong₂ _∘∙_ (normalize-many 6 3 9 f) (normalize-many 14 7 8 g))
