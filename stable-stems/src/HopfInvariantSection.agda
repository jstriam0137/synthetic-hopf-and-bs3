{-# OPTIONS --safe --cubical --guardedness --lossy-unification #-}
module HopfInvariantSection where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Equiv using (invEq; retEq; secEq; isEquiv; _≃_)
open import Cubical.Data.Int using (ℤ; pos; -_; _·_; ·rCancel; injPos; negsucNotpos)
open import Cubical.Data.Nat.Properties using (snotz)
open import Cubical.Data.Sum.Base using (_⊎_; inl; inr)
open import Cubical.Relation.Nullary.Base using (¬_)
import Cubical.HITs.PropositionalTruncation as PT
open import Cubical.Algebra.Group.Base using (Group; GroupStr)
open import Cubical.Algebra.Group.Properties using (module GroupTheory)
open import Cubical.Algebra.Group.Morphisms
open import Cubical.Algebra.Group.MorphismProperties
open import Cubical.Algebra.Group.Exact using (IsExact; ker∈im; im∈ker)
open import Cubical.Algebra.Group.Subgroup using (kerGroup; kerGroup≡)
open import Cubical.Algebra.Group.Instances.Int using (ℤGroup)
open import Cubical.Algebra.Group.ZAction using (1∈Im→isEquivℤ; _ℤ[_]·_; homPresℤ·; ℤ·≡·)
open import Cubical.Data.Nat.Base using (ℕ)

private
  Signed : ℕ → ℤ → Type₀
  Signed n k = (k ≡ pos n) ⊎ (k ≡ - pos n)

-- The exact integer column, with Hopf invariant a unit, splits the fibre
-- group off the source. No section of the mere surjectivity is chosen.
module Split {A D : Group ℓ-zero} (col : GroupHom ℤGroup A) (∂ : GroupHom A D)
  (H : GroupHom A ℤGroup) (exact : IsExact col ∂) (onto : isSurjective ∂)
  (unit : Signed 1 (fst H (fst col (pos 1)))) where
  private
    module G = GroupStr (snd A)
    module K = GroupStr (snd D)
    module Z = GroupStr (snd ℤGroup)
    orient = compGroupHom col H
    one : Signed 1 (fst orient (pos 1)) → isInIm orient (pos 1)

    one (inl x) = PT.∣ pos 1 , x ∣₁
    one (inr x) = PT.∣ - pos 1 , IsGroupHom.presinv (snd orient) (pos 1) ∙ cong -_ x ∣₁

    abstract
      auto : isEquiv (fst orient)
      auto = 1∈Im→isEquivℤ orient (one unit)
    e : ℤ ≃ ℤ
    e = fst orient , auto
    drops : (z : ℤ) → fst ∂ (fst col z) ≡ K.1g
    drops z = im∈ker (exact _) PT.∣ z , refl ∣₁

  reduced = kerGroup H
  inclusion : GroupHom reduced A
  inclusion = fst , makeIsGroupHom (λ _ _ → refl)
  restrict = compGroupHom inclusion ∂

  private
    injective : isInjective restrict
    injective (x , hx) dx = PT.rec (GroupStr.is-set (snd reduced) _ _)
      (λ { (z , p) → kerGroup≡ H (sym p
        ∙ cong (fst col) (sym (retEq e z) ∙ cong (invEq e)
          (cong (fst H) p ∙ hx ∙ sym (IsGroupHom.pres1 (snd orient))) ∙ retEq e (pos 0))
        ∙ IsGroupHom.pres1 (snd col)) })
      (ker∈im (exact x) dx)

    adjust : (x : fst A) → Σ[ u ∈ fst reduced ] (fst restrict u ≡ fst ∂ x)
    adjust x = (v , hv) , boundary
      where
      z = invEq e (fst H x)
      t = fst col z
      v = x G.· G.inv t
      hv : fst H v ≡ Z.1g
      hv = IsGroupHom.pres· (snd H) x (G.inv t)
        ∙ cong (fst H x Z.·_) (IsGroupHom.presinv (snd H) t ∙ cong Z.inv (secEq e (fst H x)))
        ∙ Z.·InvR (fst H x)
      boundary : fst ∂ v ≡ fst ∂ x
      boundary = IsGroupHom.pres· (snd ∂) x (G.inv t)
        ∙ cong (fst ∂ x K.·_) (IsGroupHom.presinv (snd ∂) t
          ∙ cong K.inv (drops z) ∙ GroupTheory.inv1g D)
        ∙ K.·IdR (fst ∂ x)

    bij : BijectionIso reduced D
    BijectionIso.fun bij = restrict
    BijectionIso.inj bij = injective
    BijectionIso.surj bij y = PT.map
      (λ { (x , p) → fst (adjust x) , snd (adjust x) ∙ p }) (onto y)

    abstract
      equiv-restrict : isEquiv (fst restrict)
      equiv-restrict = snd (fst (BijectionIsoToGroupEquiv bij))

  reduced≃fibre : GroupEquiv reduced D
  reduced≃fibre = (fst restrict , equiv-restrict) , snd restrict

  section : GroupHom D A
  section = compGroupHom (GroupEquiv→GroupHom (invGroupEquiv reduced≃fibre)) inclusion

  section-boundary : (x : fst D) → fst ∂ (fst section x) ≡ x
  section-boundary = secEq (fst reduced≃fibre)

  section-invariant : (x : fst D) → fst H (fst section x) ≡ Z.1g
  section-invariant x = snd (invEq (fst reduced≃fibre) x)

  section-unique : (x : fst A) → fst H x ≡ Z.1g → fst section (fst ∂ x) ≡ x
  section-unique x hx = cong fst (retEq (fst reduced≃fibre) (x , hx))

-- A nonzero Hopf invariant for a generator of the suspension kernel
-- makes suspension injective on the normalized representatives.
module Detect {A P : Group ℓ-zero} (H : GroupHom A ℤGroup) (E : GroupHom A P)
  (w : fst A) (nonzero : ¬ (fst H w ≡ pos 0))
  (kernel : (x : fst A) → isInKer E x → PT.∥ Σ[ k ∈ ℤ ] (k ℤ[ A ]· w ≡ x) ∥₁) where
  private
    module G = GroupStr (snd A)
    inc : GroupHom (kerGroup H) A
    inc = fst , makeIsGroupHom (λ _ _ → refl)
    restr = compGroupHom inc E

    inj : isInjective restr
    inj (x , hx) ex = PT.rec (GroupStr.is-set (snd (kerGroup H)) _ _)
      (λ { (k , p) → kerGroup≡ H (sym p ∙ cong (_ℤ[ A ]· w)
        (·rCancel (fst H w) k (pos 0)
          (ℤ·≡· k (fst H w) ∙ sym (homPresℤ· H w k) ∙ cong (fst H) p ∙ hx) nonzero)) })
      (kernel x ex)

  distinguishes : (x y : fst A)
    → fst H x ≡ pos 0 → fst H y ≡ pos 0 → fst E x ≡ fst E y → x ≡ y
  distinguishes x y hx hy p = cong fst
    (isInjective→isMono restr inj {x = x , hx} {y = y , hy} p)
