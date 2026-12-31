{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality #-}
module OddComplexProduct where

-- On (CP³)⁵ a degree-26 operation which is odd in every variable
-- is determined by its five restrictions with one variable on CP¹.
-- Successive differences factor through the six-dimensional quotients.

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.HLevels
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.GroupoidLaws using (rCancel; rUnit; symDistr)
open import Cubical.Data.Nat using (ℕ; suc; zero; _+_; +-assoc; +-comm; injSuc)
open import Cubical.Data.Sigma using (_×_)
open import Cubical.Data.Fin.Base using (Fin)
open import Cubical.Data.Unit using (Unit; tt)
import Cubical.HITs.PropositionalTruncation as T
open import Cubical.Homotopy.Loopspace using (Ω)
open import Cubical.Homotopy.Connected
open import StemSeven.JamesDimension using (Dimension; section-connectivity)
import SyntheticGeometry.Cellular.HomotopyDimension as Dim
open import OddComplexPlane using (bar)
open import OddComplexTop using (V; L; ι; q; module Cut; detect; line-dim; dim)
open import SixfoldTest using (S; power; size; product; quiet)

Slots = power V

line : (n : ℕ) → Fin (suc n) → L → Slots n → Slots (suc n)
line n (zero , _) l x = ι l , x
line (suc n) (suc i , p) l (x , xs) = x , line n (i , p) l xs

flip : (n : ℕ) → Fin n → Slots n → Slots n
flip (suc n) (zero , _) (x , xs) = bar 3 x , xs
flip (suc n) (suc i , p) (x , xs) = x , flip n (i , p) xs

private
  abstract
    slots : (n : ℕ) → Dimension (size n) (Slots n)
    slots zero = Dim.unit
    slots (suc n) = product {m = 6} {n = size n} dim (slots n)

    commute : (k n : ℕ) → k + size (suc n) ≡ 6 + (k + size n)
    commute k n = (+-assoc k 6 (size n)) ∙ cong (_+ size n) (+-comm k 6)

    tail-dim : (k n : ℕ) → k + size (suc (suc n)) ≡ 30 → k + (2 + size n) ≡ 20
    tail-dim k n p = (+-assoc k 2 (size n)) ∙ cong (_+ size n) (+-comm k 2)
      ∙ cong (2 +_) (cancel {b = 18} (sym (commute k (suc n) ∙ cong (6 +_) (commute k n)) ∙ p))
      where
      cancel : {a b : ℕ} → 12 + a ≡ 12 + b → a ≡ b
      cancel p = injSuc (injSuc (injSuc (injSuc (injSuc (injSuc
        (injSuc (injSuc (injSuc (injSuc (injSuc (injSuc p)))))))))))

module In (B : Pointed₀) (c : isConnected 27 (typ (Ω B))) (l : isOfHLevel 28 (typ (Ω B))) where
  Y = typ (Ω B)
  private
    Δ : (n : ℕ) → (Slots n → Y) → Slots n → Y
    Δ zero f _ = f tt
    Δ (suc n) f (x , xs) = Δ n (λ ys → f (x , ys) ∙ sym (f (bar 3 x , ys))) xs

    Func : Type₀ → ℕ → Type₀
    Func A m = A → Slots m → Y

    Low : (A : Type₀) (m : ℕ) → Func A m → Type₀
    Low A zero f = Unit
    Low A (suc n) f = (i : Fin (suc n)) →
      T.∥ ((a : A) (v : L) (x : Slots n) → f a (line n i v x) ≡ refl) ∥₁

    Vanish : (A : Type₀) (m : ℕ) → Func A m → Type₀
    Vanish A m f = T.∥ ((a : A) (x : Slots m) → Δ m (f a) x ≡ refl) ∥₁

    Test : (A : Type₀) → ℕ → Type₀
    Test A m = (f : Func A m) → Low A m f → Vanish A m f

    abstract
      cut : (k n : ℕ) {A : Type₀} → Dimension k A →
        k + size (suc n) ≡ 30 →
        (g : Func (S × A) n) →
        (Low (V × A) n (λ a x → g (q (fst a) , snd a) x)) →
        Low (S × A) n g
      cut k zero d h g _ = tt
      cut k (suc n) {A} d h g u i = T.rec T.squash₁ (λ v → T.map
        (λ r a x y → cong (λ z → z (snd a , x , y)) (r (fst a)))
        (detect (D → Y) conn (λ t a → g (t , fst a) (line n i (fst (snd a)) (snd (snd a))))
          (λ _ _ → refl) (λ x → funExt λ y → v (x , fst y) (fst (snd y)) (snd (snd y))))) (u i)
        where
        D : Type₀
        D = A × L × Slots n
        conn : isConnected 7 (D → Y)
        conn = section-connectivity (k + (2 + size n))
          (product {m = k} {n = 2 + size n} d (product {m = 2} {n = size n} line-dim (slots n)))
          7 (λ _ → Y) (λ _ → subst (λ r → isConnected (7 + r) Y) (sym (tail-dim k n h)) c)

    module CutSlot {A : Type₀} (n : ℕ) (f : Func A (suc n)) (u : Low A (suc n) f)
      (z : (a : A) (v : L) (x : Slots n) → f a (ι v , x) ≡ refl) where
      private
        W : Type₀
        W = A → Slots n → typ B
        w : W
        w _ _ = pt B
        h : V → w ≡ w
        h x i a y = f a (x , y) i
        module C = Cut w h (λ v i j a y → z a v y i j)
      g : Func (S × A) n
      g a x i = C.top (fst a) i (snd a) x

      formula : (x : V) (a : A) (y : Slots n) →
        g (q x , a) y ≡ f a (x , y) ∙ sym (f a (bar 3 x , y))
      formula x a y i j = C.restrict x i j a y

      abstract
        through : Vanish (S × A) n g → Vanish A (suc n) f
        through = T.map λ p a x →
          cong (λ z → Δ n z (snd x)) (sym (funExt (formula (fst x) a))) ∙ p (q (fst x) , a) (snd x)

    abstract
      remaining : (n : ℕ) {A : Type₀} (f : Func A (suc n)) (u : Low A (suc n) f)
        (g : Func (S × A) n) →
        ((x : V) (a : A) (y : Slots n) → g (q x , a) y ≡ f a (x , y) ∙ sym (f a (bar 3 x , y))) →
        Low (V × A) n (λ a x → g (q (fst a) , snd a) x)
      remaining zero f u g p = tt
      remaining (suc n) f u g p (i , t) = T.map (λ z a v y →
        p (fst a) (snd a) (line n (i , t) v y)
          ∙ cong₂ (λ x y → x ∙ sym y) (z (snd a) v (fst a , y))
              (z (snd a) v (bar 3 (fst a) , y)) ∙ rCancel refl) (u (suc i , t))

      step : (k n : ℕ) {A : Type₀} → Dimension k A →
        k + size (suc n) ≡ 30 → Test (S × A) n → Test A (suc n)
      step k n {A} d p e f u = T.rec T.squash₁ lift-slot (u (zero , tt))
        where
        lift-slot : ((a : A) (v : L) (x : Slots n) → f a (ι v , x) ≡ refl) → Vanish A (suc n) f
        lift-slot v = C.through (e C.g (cut k n d p C.g (remaining n f u C.g C.formula)))
          where
          module C = CutSlot n f u v

      end : Test (power S 5) 0
      end f _ = T.map (λ p a _ → p a) (quiet 4 (Ω B) c l (λ a → f a tt))

      five : Test Unit 5
      five = step 0 4 Dim.unit refl (step 6 3 (SixfoldTest.dim 1) refl
        (step 12 2 (SixfoldTest.dim 2) refl (step 18 1 (SixfoldTest.dim 3) refl
        (step 24 0 (SixfoldTest.dim 4) refl end))))

  Odd : (m : ℕ) → (Slots m → Y) → Type₀
  Odd m f = (i : Fin m) (x : Slots m) → f (flip m i x) ≡ sym (f x)

  private
    d : Y → Y
    d p = p ∙ p
    twice : ℕ → Y → Y
    twice zero p = p
    twice (suc n) p = twice n (d p)

    abstract
      formula : (n : ℕ) (f : Slots n → Y) → Odd n f →
        (x : Slots n) → Δ n f x ≡ twice n (f x)
      formula zero f h _ = refl
      formula (suc n) f h (x , xs) = cong (λ z → Δ n z xs)
        (funExt λ y → cong (λ p → f (x , y) ∙ sym p) (h (zero , tt) (x , y)))
        ∙ formula n (λ y → d (f (x , y)))
          (λ { (i , t) y → cong d (h (suc i , t) (x , y)) ∙ sym (symDistr _ _) }) xs

      cancel : ((p : Y) → p ∙ (p ∙ p) ≡ refl) → (n : ℕ) (p : Y) → twice n p ≡ refl → p ≡ refl
      cancel e zero p h = h
      cancel e (suc n) p h = rUnit p ∙ cong (p ∙_) (sym (cancel e n (d p) h)) ∙ e p

  abstract
    vanishes : ((p : Y) → p ∙ (p ∙ p) ≡ refl) →
      (f : Slots 5 → Y) → Odd 5 f →
      ((i : Fin 5) (v : L) (x : Slots 4) → f (line 4 i v x) ≡ refl) →
      T.∥ ((x : Slots 5) → f x ≡ refl) ∥₁
    vanishes e f h p = T.map (λ z x → cancel e 5 (f x) (sym (formula 5 f h x) ∙ z tt x))
      (five (λ _ → f) (λ i → T.∣ (λ _ → p i) ∣₁))
