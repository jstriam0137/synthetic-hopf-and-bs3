{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module CubicalCellSphere where

-- A sphere described by a single cubical cell. Index n denotes
-- dimension n+1. The suspension adjunction makes the comparison
-- natural for ordinary (not necessarily pointed) maps.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Function using (_∘_; idfun)
open import Cubical.Foundations.Pointed using (Pointed₀; pt; _→∙_; _≃∙_)
open import Cubical.Foundations.Equiv using (_≃_; compEquiv; equivToIso)
open import Cubical.Data.Sigma using (Σ-cong-equiv-snd)
open import Cubical.Foundations.Isomorphism using (isoFunInjective; Iso; iso; isoToEquiv; compIso)
open import Cubical.Data.Nat.Base using (ℕ; suc; zero)
open import Cubical.HITs.S1 using (base; loop)
open import Cubical.HITs.Susp using (north; south; merid; ΩSuspAdjointIso)
open import Cubical.HITs.Sn.Base using (S₊; S₊∙; ptSn)
open import Cubical.Homotopy.Loopspace using (Ω)
open import Cubical.Homotopy.Group.Base using (IsoΩSphereMap)

Cell : (n : ℕ) {X : Type₀} → X → Type₀
Cell zero x = x ≡ x
Cell (suc n) x = Cell n {X = x ≡ x} refl

apply : (n : ℕ) {X Y : Type₀} (f : X → Y) {x : X} → Cell n x → Cell n (f x)
apply zero f = cong f
apply (suc n) f = apply n (cong f)

adj : (n : ℕ) {X : Pointed₀} → Iso (Cell n (pt X)) (S₊∙ (suc n) →∙ X)
adj zero = IsoΩSphereMap 1
adj (suc n) {X} = compIso (adj n {Ω X}) ΩSuspAdjointIso

map : (n : ℕ) {X : Type₀} (x : X) → Cell n x → S₊ (suc n) → X
map n {X} x c = fst (Iso.fun (adj n {X , x}) c)

abstract
  map-pt : (n : ℕ) {X : Type₀} (x : X) (c : Cell n x) → map n x c (ptSn (suc n)) ≡ x
  map-pt n {X} x c = snd (Iso.fun (adj n {X , x}) c)

  natural : (n : ℕ) {X Y : Type₀} (f : X → Y) {x : X} (c : Cell n x) →
    (w : S₊ (suc n)) → f (map n x c w) ≡ map n (f x) (apply n f c) w
  natural zero f c base = refl
  natural zero f c (loop i) = refl
  natural (suc n) f c north = refl
  natural (suc n) f c south = refl
  natural (suc n) f c (merid a i) j = natural n (cong f) c a j i

  obtain : (n : ℕ) {X : Type₀} (f : S₊ (suc n) → X) →
    Σ[ c ∈ Cell n (f (ptSn (suc n))) ] map n (f (ptSn (suc n))) c ≡ f
  obtain n {X} f = Iso.inv i (f , refl) , cong fst (Iso.sec i (f , refl))
    where
    i : Iso (Cell n (f (ptSn (suc n)))) (S₊∙ (suc n) →∙ (X , f (ptSn (suc n))))
    i = adj n

private
  forget : (X : Type₀) (n : ℕ) → Iso
    (Σ[ x ∈ X ] (S₊∙ (suc n) →∙ (X , x))) (S₊ (suc n) → X)
  Iso.fun (forget X n) (x , f , q) = f
  Iso.inv (forget X n) f = f (ptSn (suc n)) , f , refl
  Iso.ret (forget X n) (x , f , q) i = q i , f , λ j → q (i ∧ j)
  Iso.sec (forget X n) f = refl

  abstract
    unique : (n : ℕ) {X : Type₀} {x y : X} {c : Cell n x} {d : Cell n y} →
      map n x c ≡ map n y d → Path (Σ[ w ∈ X ] Cell n w) (x , c) (y , d)
    unique n {X} {x} {y} {c} {d} = isoFunInjective
      (equivToIso (compEquiv (Σ-cong-equiv-snd λ a → isoToEquiv (adj n {X , a})) (isoToEquiv (forget X n))))
      (x , c) (y , d)

module At (n : ℕ) (A : Type₀) (a : A) (v : Cell n a)
  (write : {X : Type₀} (x : X) → Cell n x → A → X)
  (write-pt : {X : Type₀} (x : X) (c : Cell n x) → write x c a ≡ x)
  (write-cell : {X : Type₀} (x : X) (c : Cell n x) →
    PathP (λ i → Cell n (write-pt x c i)) (apply n (write x c) v) c)
  (eta : (f : A → A) → write (f a) (apply n f v) ≡ f) where

  private
    S = S₊ (suc n)
    g = map n a v
    p = obtain n (idfun S)
    f = write (ptSn (suc n)) (fst p)

    abstract
      fg : (x : S) → f (g x) ≡ x
      fg x = natural n f v x
        ∙ (λ i → map n (write-pt (ptSn (suc n)) (fst p) i)
          (write-cell (ptSn (suc n)) (fst p) i) x) ∙ funExt⁻ (snd p) x

      gf : g ∘ f ≡ idfun A
      gf = sym (eta (g ∘ f))
        ∙ cong (λ z → write (fst z) (snd z))
          (unique n {c = apply n (g ∘ f) v} {d = apply n (idfun A) v}
            (sym (funExt (natural n (g ∘ f) v)) ∙ funExt (λ x → cong g (fg x)) ∙ funExt (natural n (idfun A) v)))
        ∙ eta (idfun A)

  chart : (A , a) ≃∙ S₊∙ (suc n)
  chart = isoToEquiv (iso f g fg (funExt⁻ gf)) , write-pt _ _
