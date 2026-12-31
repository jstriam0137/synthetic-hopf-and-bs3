{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module GradedInterchange where

-- The two orders in a join square differ by the Koszul sign.
-- Only repeated ordinary suspension and the sphere cup law are used.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Function using (_∘_)
open import Cubical.Foundations.Pointed using (_→∙_; _∘∙_)
open import Cubical.Data.Nat using (ℕ; zero; suc; _+_; _·_; isSetℕ; ·-comm)
open import Cubical.HITs.Sn using (S₊; invSphere; invSphere'; invSphere'≡; σS; σ-invSphere)
open import Cubical.HITs.Sn.Multiplication using (-S^; -S^-comp; -S^²; -S^·2)
open import Cubical.HITs.Susp using (north; south; merid; suspFun; suspFun∙; suspFunComp)
open import Cubical.HITs.SetTruncation using (∣_∣₂)
open import Cubical.Homotopy.Group.Base using (-Π; π'Gr; π'∘∙Hom)
open import Cubical.Algebra.Group.Base using (GroupStr; Group₀)
open import SuspensionComposition using (S; raise; iterate; module Along; module Post)
open import SuspensionCup using (cup; swap; natural; ext)
open import JoinCompositionClass using (mark-path)
open import JoinInterchange using (normalize-many)

private
  D : ℕ → Type₀
  D n = S₊ (suc (suc n))

  suspend : (a b k : ℕ) → S a →∙ S b → D (k + a) → D (k + b)
  suspend a b k f = fst (Along.ordinary a b (suc k) f)

  abstract
    signs : (a b : ℕ) (f : S₊ (suc a) → S₊ (suc b)) (n : ℕ) (x : D a) →
      suspFun f (-S^ n x) ≡ -S^ n (suspFun f x)
    signs a b f zero x = refl
    signs a b f (suc n) x = flip (-S^ n x) ∙ cong invSphere (signs a b f n x)
      where
      flip : (z : D a) → suspFun f (invSphere z) ≡ invSphere (suspFun f z)
      flip north = refl
      flip south = refl
      flip (merid w i) = refl

    close : {i j : ℕ} (p : i ≡ j) (q : j ≡ i) {x z : D i} {y : D j} →
      PathP (λ t → D (p t)) x y → PathP (λ t → D (q t)) y z → x ≡ z
    close {i} p q {x} {z} t u = subst (λ r → PathP (λ j → D (r j)) x z)
      (isSetℕ i i (p ∙ q) refl) (compPathP' {B = D} {p = p} {q = q} t u)

-- Swapping once before and once after a map in the first factor.
twist : ℕ → ℕ → ℕ → ℕ
twist k a b = suc k · suc a + suc k · suc b

module Edge (a b k : ℕ) (f : S a →∙ S b) (p : a + k ≡ k + a) (q : b + k ≡ k + b)
  (F : D (a + k) → D (b + k))
  (lift : PathP (λ i → D (p i) → D (q i)) F (suspend a b k f)) where

  abstract
    first : (x : S₊ (suc a)) (y : S₊ (suc k)) →
      F (cup (suc a) k x y) ≡ -S^ (twist k a b) (cup (suc b) k (fst f x) y)
    first x y = close q (sym q)
      (λ i → lift i (swap a k p x y i))
      result
      where
      n m : ℕ
      n = suc k · suc a
      m = suc b · suc k
      left : D (k + a)
      left = cup (suc k) a y x
      right : D (b + k)
      right = cup (suc b) k (fst f x) y
      result : PathP (λ i → D (q (~ i))) (suspend a b k f (-S^ n left))
        (-S^ (twist k a b) right)
      result = (signs (k + a) (k + b) (fst (Along.ordinary a b k f)) n left
        ∙ cong (-S^ {suc (suc (k + b))} n) (natural a b f (suc k) y x))
        ◁ (λ i → -S^ {suc (suc (q (~ i)))} n (swap k b (sym q) y (fst f x) i))
        ▷ (-S^-comp n m right ∙ cong (λ j → -S^ {suc (suc (b + k))} (n + j) right) (·-comm (suc b) (suc k)))

private
  abstract
    -- Reflection in one suspension coordinate is homotopic
    -- to reflection in the adjacent coordinate.
    move : (n : ℕ) → suspFun (invSphere {suc (suc n)}) ≡ invSphere
    move n = collapse ∙ funExt reverse ∙ funExt invSphere'≡
      where
      normalize : D (suc n) → D (suc n)
      normalize north = north
      normalize south = north
      normalize (merid x i) = σS (invSphere x) i
      collapse : suspFun (invSphere {suc (suc n)}) ≡ normalize
      collapse t north = north
      collapse t south = merid north (~ t)
      collapse t (merid x i) = compPath-filler (merid (invSphere x)) (sym (merid north)) t i
      reverse : (z : D (suc n)) → normalize z ≡ invSphere' z
      reverse north = refl
      reverse south = refl
      reverse (merid x i) j = σ-invSphere (suc n) x j i

    negative : (n m : ℕ) (f : D n → D m) →
      suspFun (invSphere ∘ f) ≡ fst (-Π (suspFun∙ f))
    negative n m f = suspFunComp invSphere f
      ∙ cong (_∘ suspFun f) (move m)
      ∙ funExt (λ x → sym (signs (suc n) (suc m) f 1 x))
      ∙ funExt (λ x → cong (suspFun f) (sym (invSphere'≡ x)))
      ∙ funExt (λ { north → refl ; south → refl ; (merid x i) → refl })

-- With sphere dimensions A, B and C, D, the four signs add up to
-- (A+B)(C+D), with the same parity as (A-B)(C-D).
crossings : ℕ → ℕ → ℕ → ℕ → ℕ
crossings a b c d = twist c a b + twist d a b

module Square (a b c d : ℕ) (f : S a →∙ S b) (g : S c →∙ S d)
  (p : a + c ≡ c + a) (q : b + c ≡ c + b)
  (r : a + d ≡ d + a) (s : b + d ≡ d + b)
  (F : D (a + c) → D (b + c)) (H : D (a + d) → D (b + d))
  (liftF : PathP (λ i → D (p i) → D (q i)) F (suspend a b c f))
  (liftH : PathP (λ i → D (r i) → D (s i)) H (suspend a b d f)) where

  private
    module Top = Edge a b c f p q F liftF
    module Bottom = Edge a b d f r s H liftH
    i = twist c a b
    j = twist d a b

  x = suspend c d b g ∘ F
  y = H ∘ suspend c d a g

  private
    abstract
      compare : (u : S₊ (suc a)) (v : S₊ (suc c)) →
        x (cup (suc a) c u v) ≡ -S^ (crossings a b c d) (y (cup (suc a) c u v))
      compare u v = cong (suspend c d b g) (Top.first u v)
        ∙ signs (b + c) (b + d) (fst (Along.ordinary c d b g)) i (cup (suc b) c (fst f u) v)
        ∙ cong (-S^ {suc (suc (b + d))} i)
          (natural c d g (suc b) (fst f u) v ∙ sym (-S^² j z)
          ∙ cong (-S^ {suc (suc (b + d))} j)
            (sym (Bottom.first u (fst g v)) ∙ cong H (sym (natural c d g (suc a) u v))))
        ∙ -S^-comp i j (y (cup (suc a) c u v))
        where
        z : D (b + d)
        z = cup (suc b) d (fst f u) (fst g v)

  target = π'Gr (suc (suc (a + c))) (S (suc (suc (b + d))))
  module G = GroupStr (snd target)
  abstract
    even : (k : ℕ) → crossings a b c d ≡ k + k →
      ∣ suspFun∙ x ∣₂ ≡ ∣ suspFun∙ y ∣₂
    even k e = mark-path (suc (a + c)) (b + d) (suspFun∙ x) (suspFun∙ y)
      (ext a c (suc (b + d)) x y λ u v → compare u v
        ∙ cong (λ n → -S^ n (y (cup (suc a) c u v))) e ∙ -S^·2 k _)

    odd : (k : ℕ) → crossings a b c d ≡ suc (k + k) →
      ∣ suspFun∙ x ∣₂ ≡ G.inv ∣ suspFun∙ y ∣₂
    odd k e = mark-path (suc (a + c)) (b + d) (suspFun∙ x) (-Π (suspFun∙ y))
      (ext a c (suc (b + d)) x (invSphere ∘ y) (λ u v → compare u v
        ∙ cong (λ n → -S^ n (y (cup (suc a) c u v))) e ∙ cong invSphere (-S^·2 k _))
        ∙ negative (a + c) (b + d) y)

  -- The two alignment paths can be given by normalize-many. Their
  -- explicit endpoints keep the dimension arithmetic out of reduction.
  module Raised
    {u : S (suc (suc (a + c))) →∙ S (suc (suc (b + c)))}
    {v : S (suc (suc (a + d))) →∙ S (suc (suc (b + d)))}
    (l : suspFun∙ F ≡ u) (h : suspFun∙ H ≡ v) where
    left = ∣ raise c d (suc (suc b)) g ∘∙ u ∣₂
    right = ∣ v ∘∙ raise c d (suc (suc a)) g ∣₂

    private
      abstract
        lhs : ∣ suspFun∙ x ∣₂ ≡ left
        lhs = mark-path (suc (a + c)) (b + d) (suspFun∙ x)
          (Along.ordinary c d (suc (suc b)) g ∘∙ suspFun∙ F)
          (suspFunComp (suspend c d b g) F)
          ∙ cong ∣_∣₂ (cong₂ _∘∙_ (normalize-many c d (suc (suc b)) g) l)
        rhs : ∣ suspFun∙ y ∣₂ ≡ right
        rhs = mark-path (suc (a + c)) (b + d) (suspFun∙ y)
          (suspFun∙ H ∘∙ Along.ordinary c d (suc (suc a)) g)
          (suspFunComp H (suspend c d a g))
          ∙ cong ∣_∣₂ (cong₂ _∘∙_ h (normalize-many c d (suc (suc a)) g))

    abstract
      positive : (k : ℕ) → crossings a b c d ≡ k + k → left ≡ right
      positive k e = sym lhs ∙ even k e ∙ rhs

      negative-sign : (k : ℕ) → crossings a b c d ≡ suc (k + k) → left ≡ G.inv right
      negative-sign k e = sym lhs ∙ odd k e ∙ cong G.inv rhs

-- Reflect the comparison back along any injective suspension and
-- send it to the desired target (a section, or the stable stem itself).
open import Cubical.Foundations.Equiv using (invEq; retEq; isEquiv)
open import Cubical.Algebra.Group.Morphisms using (IsGroupHom; GroupHom)

module Reflect (n d k : ℕ) (stable : isEquiv (fst (iterate n d k)))
  {Y : Group₀} (project : GroupHom (π'Gr n (S d)) Y) where
  private
    E = iterate n d k
    module A = GroupStr (snd (π'Gr n (S d)))
    module H = GroupStr (snd (π'Gr (k + n) (S (k + d))))
    module B = GroupStr (snd Y)
    open IsGroupHom
    abstract
      present : (m : ℕ) (f : S m →∙ S d) (g : S n →∙ S m) →
        fst E ∣ f ∘∙ g ∣₂ ≡ ∣ raise m d k f ∘∙ raise n m k g ∣₂
      present m f g = Post.natural n m d f k ∣ g ∣₂
        ∙ cong (fst (π'∘∙Hom (k + n) (raise m d k f)))
          (Along.computes n m k g ∙ cong ∣_∣₂ (normalize-many n m k g))

      cancel : (x y : fst (π'Gr n (S d))) → fst E x ≡ fst E y → x ≡ y
      cancel x y t = sym (retEq (fst E , stable) x)
        ∙ cong (invEq (fst E , stable)) t ∙ retEq (fst E , stable) y

  module At (m l : ℕ) (f : S m →∙ S d) (g : S n →∙ S m)
    (u : S l →∙ S d) (v : S n →∙ S l) where
    left = ∣ raise m d k f ∘∙ raise n m k g ∣₂
    right = ∣ raise l d k u ∘∙ raise n l k v ∣₂
    abstract
      positive : {a b : fst Y} → a ≡ fst project ∣ f ∘∙ g ∣₂ → b ≡ fst project ∣ u ∘∙ v ∣₂ →
        left ≡ right → a ≡ b
      positive p q t = p ∙ cong (fst project) (cancel ∣ f ∘∙ g ∣₂ ∣ u ∘∙ v ∣₂
        (present m f g ∙ t ∙ sym (present l u v))) ∙ sym q

      negative-sign : {a b : fst Y} → a ≡ fst project ∣ f ∘∙ g ∣₂ → b ≡ fst project ∣ u ∘∙ v ∣₂ →
        left ≡ H.inv right → a ≡ B.inv b
      negative-sign p q t = p ∙ cong (fst project) (cancel ∣ f ∘∙ g ∣₂ (A.inv ∣ u ∘∙ v ∣₂)
        (present m f g ∙ t ∙ cong H.inv (sym (present l u v))
          ∙ sym (presinv (snd E) ∣ u ∘∙ v ∣₂)))
        ∙ presinv (snd project) ∣ u ∘∙ v ∣₂ ∙ cong B.inv (sym q)
