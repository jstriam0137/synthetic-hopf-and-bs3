{-# OPTIONS --safe --cubical --guardedness --lossy-unification #-}
-- Adapted from HopfPrimitiveSquare in the third-stem proof.
module StemSeven.PrimitiveSquare where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.Isomorphism using (Iso)
open import Cubical.Foundations.Equiv
open import Cubical.Data.Nat using (ℕ; zero; suc; snotz; injSuc; 0≡m·0; isSetℕ)
import Cubical.Data.Nat as N
open import Cubical.Data.Int using (ℤ; pos; _·_; abs; abs·; abs→⊎; ⊎→abs)
open import Cubical.Data.Sum.Base using (inl)
import Cubical.Data.Empty as Empty
open import Cubical.Data.Sigma.Base using (_×_)
open import Cubical.Data.Unit using (tt)
open import Cubical.HITs.Sn.Base using (S₊; S₊∙)
open import Cubical.HITs.Pushout using (Pushout)
open import Cubical.Algebra.Group.Base using (Group)
open import Cubical.Algebra.Group.Instances.Int using (ℤGroup)
open import Cubical.Algebra.Group.Morphisms using (GroupHom; GroupEquiv)
open import Cubical.Algebra.Group.MorphismProperties
  using (makeIsGroupHom; GroupIso→GroupEquiv; compGroupIso; compGroupHom; GroupEquiv→GroupHom; GroupEquiv→GroupIso; invGroupEquiv)
open import Cubical.Algebra.Group.ZAction using (_ℤ[_]·_; homPresℤ·; ℤ·≡·; rUnitℤ·ℤ; groupEquivPresGen)
open import Cubical.ZCohomology.Base using (coHom)
open import Cubical.ZCohomology.GroupStructure using (coHomGr)
open import Cubical.ZCohomology.RingStructure.CupProduct using (_⌣_)
open import Cubical.ZCohomology.RingStructure.RingLaws using (leftDistr-⌣; rightDistr-⌣)
import Cubical.ZCohomology.Gysin as Gysin
open import Cubical.Homotopy.HopfInvariant.Base
  using (HopfInvariant; HopfInvariantPush; Hopfα; Hopfα-Iso; Hopfα-Iso-α; Hopfβ-Iso)
open import Cubical.Homotopy.HopfInvariant.HopfMap using (isGenerator≃ℤ; PushoutReplaceBase)

private
  factor-one : (m n : ℕ) → m N.· n ≡ 1 → n ≡ 1
  factor-one zero _ p = Empty.rec (snotz (sym p))
  factor-one (suc m) zero p = Empty.rec (snotz (sym p ∙ sym (0≡m·0 (suc m))))
  factor-one (suc m) (suc zero) _ = refl
  factor-one (suc m) (suc (suc n)) p = Empty.rec (snotz (injSuc p))

  unit-divisor : (m n : ℤ) → abs (m · n) ≡ 1 → abs n ≡ 1
  unit-divisor m n p = factor-one (abs m) (abs n) (sym (abs· m n) ∙ p)

  value : {D : Group ℓ-zero} (φ : GroupHom D ℤGroup) (k : ℤ) (v : fst D)
    → fst φ (k ℤ[ D ]· v) ≡ k · fst φ v
  value φ k v = homPresℤ· φ v k ∙ sym (ℤ·≡· k (fst φ v))

  decompose : {D : Group ℓ-zero} (d : GroupEquiv D ℤGroup)
    (a : fst D) → fst (fst d) a ≡ pos 1 → (u : fst D)
    → u ≡ (fst (fst d) u ℤ[ D ]· a)
  decompose {D} d a unit u = sym (retEq (fst d) u) ∙ cong (invEq (fst d))
    (sym (rUnitℤ·ℤ k) ∙ cong (k ℤ[ ℤGroup ]·_) (sym unit)
      ∙ sym (homPresℤ· (GroupEquiv→GroupHom d) a k)) ∙ retEq (fst d) _
    where k = fst (fst d) u

-- Transport a primitive class across a group equivalence.
primitive-image : {A B : Group ℓ-zero} (e : GroupEquiv A B) (x : fst A)
  → isGenerator≃ℤ A x → isGenerator≃ℤ B (fst (fst e) x)
primitive-image e x (φ , p) = compGroupIso (GroupEquiv→GroupIso (invGroupEquiv e)) φ ,
  cong (λ v → abs (Iso.fun (fst φ) v)) (retEq (fst e) x) ∙ p

private
  module Bilinear (D T : Group ℓ-zero) (b : fst D → fst D → fst T)
    (r : (y : fst D) → GroupHom D T) (l : (x : fst D) → GroupHom D T)
    (rβ : (x y : fst D) → fst (r y) x ≡ b x y)
    (lβ : (x y : fst D) → fst (l x) y ≡ b x y) where

    divisor : (bot : GroupEquiv D ℤGroup) (top : GroupEquiv T ℤGroup) (a : fst D)
      → fst (fst bot) a ≡ pos 1 → (u : fst D)
      → abs (fst (fst top) (b u u)) ≡ 1 → abs (fst (fst top) (b a a)) ≡ 1
    divisor bot top a unit u prim = unit-divisor k v
      (unit-divisor k (k · v) (cong abs (sym twice) ∙ prim))
      where
      k = fst (fst bot) u
      v = fst (fst top) (b a a)
      split = decompose {D = D} bot a unit u
      t = fst (fst top)
      t-hom = GroupEquiv→GroupHom top
      rr = compGroupHom {F = D} {G = T} {H = ℤGroup} (r u) t-hom
      ll = compGroupHom {F = D} {G = T} {H = ℤGroup} (l a) t-hom
      outer : t (b u u) ≡ k · t (b a u)
      outer = cong t (sym (rβ u u)) ∙ cong (fst rr) split ∙ value {D = D} rr k a
        ∙ cong (λ c → k · t c) (rβ a u)
      inner : t (b a u) ≡ k · v
      inner = cong t (sym (lβ a u)) ∙ cong (fst ll) split ∙ value {D = D} ll k a
        ∙ cong (λ c → k · t c) (lβ a a)
      twice : t (b u u) ≡ k · (k · v)
      twice = outer ∙ cong (k ·_) inner

-- Keep sphere dimensions general while comparing the standard generator
-- and the two integral cohomology coordinates of a Hopf mapping cone.
private
  module Coordinates (n : ℕ) (f : S₊∙ (3 N.+ (n N.+ n)) →∙ S₊∙ (2 N.+ n)) where
    C' = HopfInvariantPush n (fst f)
    opaque
      low : GroupEquiv (coHomGr (2 N.+ n) C') ℤGroup
      low = GroupIso→GroupEquiv {G = coHomGr (2 N.+ n) C'} {H = ℤGroup} (Hopfα-Iso n f)
      high : GroupEquiv (coHomGr (4 N.+ (n N.+ n)) C') ℤGroup
      high = GroupIso→GroupEquiv {G = coHomGr (4 N.+ (n N.+ n)) C'} {H = ℤGroup} (Hopfβ-Iso n f)
      α : coHom (2 N.+ n) C'
      α = Hopfα n f
      low-α : fst (fst low) α ≡ pos 1
      low-α = Hopfα-Iso-α n f
      high-square : HopfInvariant n f ≡ fst (fst high)
        (subst (λ k → coHom k C') (λ i → suc (suc (suc (N.+-suc n n i)))) (α ⌣ α))
      high-square = refl

module Cofiber (f : S₊∙ 15 →∙ S₊∙ 8) where
  C = HopfInvariantPush 6 (fst f)

  private
    cup-right : (y : coHom 8 C) → GroupHom (coHomGr 8 C) (coHomGr 16 C)
    fst (cup-right y) v = v ⌣ y
    snd (cup-right y) = makeIsGroupHom {G = snd (coHomGr 8 C)} {H = snd (coHomGr 16 C)}
      (λ v w → rightDistr-⌣ 8 8 v w y)
    cup-left : (x : coHom 8 C) → GroupHom (coHomGr 8 C) (coHomGr 16 C)
    fst (cup-left x) v = x ⌣ v
    snd (cup-left x) = makeIsGroupHom {G = snd (coHomGr 8 C)} {H = snd (coHomGr 16 C)}
      (leftDistr-⌣ 8 8 x)
    module Cup = Bilinear (coHomGr 8 C) (coHomGr 16 C) _⌣_ cup-right cup-left
      (λ _ _ → refl) (λ _ _ → refl)
  private
    module Z = Coordinates 6 f
    in-upper : HopfInvariant 6 f ≡ fst (fst Z.high) (Z.α ⌣ Z.α)
    in-upper = Z.high-square ∙ cong (fst (fst Z.high))
      (cong (λ p → subst (λ n → coHom n C) p (Z.α ⌣ Z.α))
        (isSetℕ 16 16 (λ i → suc (suc (suc (N.+-suc 6 6 i)))) refl) ∙ transportRefl (Z.α ⌣ Z.α))

  primitive-square→unit : (u : coHom 8 C) → isGenerator≃ℤ (coHomGr 16 C) (u ⌣ u)
    → abs (HopfInvariant 6 f) ≡ 1
  primitive-square→unit u (coord , prim) = cong abs in-upper
    ∙ Cup.divisor Z.low Z.high Z.α Z.low-α u (⊎→abs _ 1
      (groupEquivPresGen (coHomGr 16 C) (GroupIso→GroupEquiv coord)
        (u ⌣ u) (abs→⊎ _ 1 prim) Z.high))

  primitive-square-along : {X : Type₀} → X ≡ C → (u : coHom 8 X)
    → isGenerator≃ℤ (coHomGr 16 X) (u ⌣ u) → abs (HopfInvariant 6 f) ≡ 1
  primitive-square-along p = subst (λ X → (u : coHom 8 X)
    → isGenerator≃ℤ (coHomGr 16 X) (u ⌣ u) → abs (HopfInvariant 6 f) ≡ 1)
    (sym p) primitive-square→unit

  -- Replacing sphere coordinates on a total space preserves its mapping cone.
  from-total : (P : S₊ 8 → Type₀) (total : Σ (S₊ 8) P ≃ S₊ 15)
    → ((x : S₊ 15) → fst f x ≡ fst (invEq total x))
    → Gysin.preThom.Ẽ (S₊∙ 8) P ≡ C
  from-total P total eq = sym
    (cong (λ g → Pushout (λ (_ : S₊ 15) → tt) g) (funExt eq)
      ∙ PushoutReplaceBase (invEquiv total))
