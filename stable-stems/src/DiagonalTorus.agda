{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module DiagonalTorus where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Equiv
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.GroupoidLaws using (cong-∙)
open import Cubical.HITs.Sn using (S₊; S₊∙; σS)
open import Cubical.HITs.Sn.Multiplication using (sphere→Join)
open import Cubical.HITs.Join using (join; inl; inr; push)
open import Cubical.Homotopy.Whitehead using ([_∣_]-pre; [_∣_])
open import Cubical.Homotopy.Loopspace using (Ω; Ω→)
open import Cubical.Homotopy.EilenbergMacLane.Properties using
  (EM≃ΩEM+1; EM→ΩEM+1-gen; EM→ΩEM+1-gen-0ₖ)
open import Cubical.Algebra.AbGroup.Instances.Int using (ℤAbGroup)
open import TorusSmallRestriction using (BT)
import DiagonalWhitehead as W

T = typ BT
o = pt BT
Line : T → Type₀
Line x = o ≡ x

private
  chart = EM≃ΩEM+1 {G = ℤAbGroup} 1
  at : (x : T) → Line o → x ≡ x
  at x u = EM→ΩEM+1-gen 1 x (invEq chart u)
  zero : (u : Line o) → u ≡ at o u
  zero u = sym (EM→ΩEM+1-gen-0ₖ {G = ℤAbGroup} 1 (invEq chart u) ∙ secEq chart u)

whitehead : S₊∙ 3 →∙ S₊∙ 2
whitehead = [ idfun∙ (S₊∙ 2) ∣ idfun∙ (S₊∙ 2) ]

module At {ℓ : Level} {B : Type ℓ} (t : T → B)
  (s : S₊∙ 2 ≃∙ (fiber t (t o) , (o , refl))) where
  private
    F = fiber t (t o)
    e : F
    e = o , refl

    v = ≃∙map s
    loop : S₊ 1 → e ≡ e
    loop z = sym (Ω→ v .fst (σS z ∙ refl))

  right : S₊ 1 → Line o
  right z = cong fst (loop z)

  private
    module R = W.On o t (λ x z → at x (right z)) loop (λ z → zero (right z))
    w = [ idfun∙ (S₊∙ 2) ∣ idfun∙ (S₊∙ 2) ]-pre

    align : (x : join (S₊ 1) (S₊ 1)) → v .fst (w .fst x) ≡ R.bracket x
    align (inl z) = v .snd
    align (inr z) = v .snd
    align (push z u i) j = path j i
      where
      p = σS u ∙ refl
      q = σS z ∙ refl
      path : PathP (λ j → v .snd j ≡ v .snd j)
        (cong (v .fst) (p ∙ q)) (sym (loop u) ∙ sym (loop z))
      path = toPathP (fromPathP {A = λ j → v .snd j ≡ v .snd j}
        (λ j → doubleCompPath-filler (sym (v .snd)) (cong (v .fst) (p ∙ q)) (v .snd) j)
        ∙ Cubical.Homotopy.Loopspace.Ω→pres∙ v p q)

  open R public using (diagonal; boundary; include)

  test : S₊ 3 → t o ≡ t o
  test y = diagonal o (boundary (sphere→Join 1 1 y))

  abstract
    on-origin : (y : S₊ 3) → include (test y) ≡ s .fst .fst (whitehead .fst y)
    on-origin y = R.evaluation z ∙ sym (align z)
      where
      z : join (S₊ 1) (S₊ 1)
      z = sphere→Join 1 1 y
