{-# OPTIONS --safe --cubical --guardedness --lossy-unification #-}
-- Adapted from QuaternionicThomSquare in the third-stem proof.
module StemSeven.ThomSquare where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Isomorphism using (Iso)
open import Cubical.Foundations.GroupoidLaws using (rCancel)
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.Pointed.Homogeneous
open import Cubical.Data.Nat.Base using (ℕ)
open import Cubical.Data.Unit using (tt)
open import Cubical.HITs.Pushout using (inl; inr; push)
open import Cubical.HITs.Sn.Base using (S₊; S₊∙)
open import Cubical.HITs.Susp.Base using (Susp; north; south; merid)
import Cubical.HITs.SetTruncation as ST
open import Cubical.ZCohomology.Base
open import Cubical.ZCohomology.GroupStructure using (0ₖ)
open import Cubical.ZCohomology.Properties using (isHomogeneousKn)
open import Cubical.ZCohomology.RingStructure.CupProduct using (_⌣ₖ_; _⌣_)
open import Cubical.ZCohomology.RingStructure.RingLaws using (⌣ₖ-0ₖ)
import Cubical.ZCohomology.Gysin as G

-- On a fibre suspension, move the first cup factor to the south pole.
-- At the north pole the second factor vanishes, so this move is coherent.
private
  infixr 35 _cup_
  _cup_ : coHomK 8 → coHomK 8 → coHomK 16
  _cup_ = _⌣ₖ_ {n = 8} {m = 8}

  slide : {A K L M : Type₀} (m : K → L → M) (l₀ : L) (m₀ : M)
    (vanish : (x : K) → m x l₀ ≡ m₀)
    (f : Susp A → K) (c : Susp A → L) (at-north : c north ≡ l₀)
    → (t : Susp A) → m (f t) (c t) ≡ m (f south) (c t)
  slide {A} {K} {L} {M} m l₀ m₀ vanish f c at-north = go
    where
    z : (x : K) → m x (c north) ≡ m₀
    z x = cong (m x) at-north ∙ vanish x

    face : {b : L} (q : c north ≡ b) {a d : K} (p : a ≡ d)
      → PathP (λ i → m (p i) (q i) ≡ m d (q i)) (z a ∙ sym (z d)) refl
    face q {a} = J (λ d p → PathP (λ i → m (p i) (q i) ≡ m d (q i))
      (z a ∙ sym (z d)) refl) (rCancel (z a) ◁ (λ i → refl))

    go : (t : Susp A) → m (f t) (c t) ≡ m (f south) (c t)
    go north = z (f north) ∙ sym (z (f south))
    go south = refl
    go (merid a i) = face (cong c (merid a)) (cong f (merid a)) i

module FibreSquare (B : Pointed₀) (P : typ B → Type₀)
  (c : (b : typ B) → G.preThom.Q B P b →∙ coHomK-ptd 8) where
  module T = G.preThom B P
  private
    E : Pointed₀
    E = T.Ẽ , inl tt
    u : E →∙ coHomK-ptd 8
    u = Iso.fun (T.ι 8) c
    sq : E →∙ coHomK-ptd 16
    fst sq z = fst u z cup fst u z
    snd sq = cong (λ x → x cup x) (snd u) ∙ ⌣ₖ-0ₖ 8 8 (0ₖ 8)

    point : (b : typ B) → Susp (P b) → T.Ẽ
    point b t = T.funFE (inr (b , t))

    read : (k : ℕ) (h : E →∙ coHomK-ptd k) (b : typ B) (t : Susp (P b))
      → fst (Iso.inv (T.ι k) h b) t ≡ fst h (point b t)
    read k h b north = refl
    read k h b south = refl
    read k h b (merid a i) = refl

    u-read : (b : typ B) (t : Susp (P b)) → fst u (point b t) ≡ fst (c b) t
    u-read b t = sym (read 8 u b t) ∙ cong (λ h → fst (h b) t) (Iso.ret (T.ι 8) c)

    f : (b : typ B) → T.Q b →∙ coHomK-ptd 16
    fst (f b) t = fst (c b) south cup fst (c b) t
    snd (f b) = cong (fst (c b) south cup_) (snd (c b)) ∙ ⌣ₖ-0ₖ 8 8 (fst (c b) south)

    calculation : (b : typ B) → Iso.inv (T.ι 16) sq b ≡ f b
    calculation b = →∙Homogeneous≡ (isHomogeneousKn 16) (funExt λ t →
      read 16 sq b t
      ∙ cong (λ x → x cup x) (u-read b t)
      ∙ slide _cup_ (0ₖ 8) (0ₖ 16) (⌣ₖ-0ₖ 8 8) (fst (c b)) (fst (c b)) (snd (c b)) t)

  U : coHom 8 T.Ẽ
  U = ST.∣ fst u ∣₂

  square-formula : U ⌣ U ≡ ST.∣ fst (Iso.fun (T.ι 16) f) ∣₂
  square-formula = cong (λ h → ST.∣ fst h ∣₂)
    (sym (Iso.sec (T.ι 16) sq) ∙ cong (Iso.fun (T.ι 16)) (funExt calculation))

module Square (B : Pointed₀) (P : typ B → Type₀)
  (conB : (x y : typ B) → ST.∥ x ≡ y ∥₂)
  (Q-is : Iso (Susp (P (pt B))) (S₊ 8))
  (Q-ptd : Iso.fun Q-is north ≡ pt (S₊∙ 8)) where
  module T = G.preThom B P
  module Gy = G.Gysin B P conB 8 Q-is Q-ptd
  module Fibre = FibreSquare B P Gy.c
  U = Fibre.U

  square-is-thom-euler : U ⌣ U ≡ ST.map fst (fst (fst (Gy.ϕ 8)) Gy.e)
  square-is-thom-euler = Fibre.square-formula
