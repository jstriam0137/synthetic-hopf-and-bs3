{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module SevenFibreExact where

-- Transport the fibre sequence along its bottom comparison and
-- along the two suspension-loop adjunctions.
open import Cubical.Foundations.Prelude hiding (lower)
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.Pointed.Homogeneous using (isHomogeneousPath; →∙Homogeneous≡)
open import Cubical.Foundations.Equiv using (isEquiv; invEq; retEq; secEq)
open import Cubical.Foundations.Isomorphism using (Iso)
open import Cubical.Data.Nat.Base using (ℕ; suc)
open import Cubical.HITs.Sn.Base using (S₊; S₊∙)
open import Cubical.HITs.Susp using (toSuspPointed)
import Cubical.HITs.PropositionalTruncation as T
import Cubical.HITs.SetTruncation as ST
open import Cubical.Homotopy.Group.Base using (π'; π'Gr; π'∘∙Hom)
open import Cubical.Homotopy.Group.LES using (module π'LES)
open import Cubical.Homotopy.Group.SuspensionMap using (suspMapπ'Hom; bot□)
open import Cubical.Algebra.Group.Morphisms
  using (GroupEquiv; GroupHom; IsGroupHom; isInIm; isInKer; isInjective)
open import Cubical.Algebra.Group.MorphismProperties
  using (GroupEquiv→GroupHom; invGroupEquiv; compGroupHom)
open import SevenFibreHopf using (James; H; module Source; module Target)

private
  open IsGroupHom
  X = S₊∙ 6
  σ = toSuspPointed X

module Degree (h : James) (j : X →∙ π'LES.fib h)
  (triangle : (x : S₊ 6) → fst (fst j x) ≡ fst σ x)
  (n : ℕ) (e : isEquiv (fst (π'∘∙Hom n j))) where

  private
    module F = π'LES h
    include = π'∘∙Hom n j
    project = F.fib→A n
    chart : GroupEquiv (π'Gr n X) (π'Gr n F.fib)
    chart = (fst include , e) , snd include
    back = GroupEquiv→GroupHom (invGroupEquiv chart)
    adj = fst (Source.adj n)
    E = suspMapπ'Hom {A = X} n

  boundary : GroupHom (π'Gr (suc (suc n)) (S₊∙ 13)) (π'Gr n X)
  boundary = compGroupHom (Target.down (suc n)) (compGroupHom (F.B→fib n) back)

  private
    abstract
      square : (x : fst (π'Gr n X)) → fst E x ≡ Iso.fun adj (fst project (fst include x))
      square = ST.elim (λ _ → ST.isSetPathImplicit) λ u →
        cong ST.∣_∣₂ (bot□ {A = X} n u)
        ∙ cong (Iso.fun adj) (cong ST.∣_∣₂ (→∙Homogeneous≡ (isHomogeneousPath _ _)
          (funExt (λ a → sym (triangle (fst u a))))))

      lower : (x : fst (π'Gr n X)) → fst project (fst include x) ≡ Iso.inv adj (fst E x)
      lower x = sym (Iso.ret adj _) ∙ cong (Iso.inv adj) (sym (square x))

  abstract
    previous : (x : fst (π'Gr n X)) → isInKer E x → isInIm boundary x
    previous x p = T.map (λ { (y , r) → fst (Target.up (suc n)) y ,
      cong (fst back) (cong (fst (F.B→fib n)) (Iso.ret (fst (Target.adj (suc n))) y)
        ∙ r) ∙ retEq (fst chart) x })
      (F.Ker-fib→A⊂Im-B→fib n (fst include x)
        (lower x ∙ cong (Iso.inv adj) p ∙ pres1 (snd (Source.down n))))

    injective : isContr (π' (suc (suc (suc n))) (S₊∙ 13)) → isInjective E
    injective c x p = T.rec (ST.squash₂ _ _) (λ { (z , r) → sym r
      ∙ cong (fst boundary) (isContr→isProp c z _) ∙ pres1 (snd boundary) }) (previous x p)

    annihilate : (x : fst (π'Gr n X)) → isInKer (H h n) (fst E x)
    annihilate x = cong (fst (Target.up n)) (F.Im-fib→A⊂Ker-A→B n _
      T.∣ fst include x , lower x ∣₁) ∙ pres1 (snd (Target.up n))

    exact : (x : π' (suc (suc n)) (S₊∙ 7)) → isInKer (H h n) x → isInIm E x
    exact x p = T.map (λ { (a , r) → fst back a , square (fst back a)
      ∙ cong (Iso.fun adj) (cong (fst project) (secEq (fst chart) a) ∙ r)
      ∙ Iso.sec adj x })
      (F.Ker-A→B⊂Im-fib→A n (Iso.inv adj x)
        (sym (Iso.ret (fst (Target.adj n)) _) ∙ cong (fst (Target.down n)) p
          ∙ pres1 (snd (Target.down n))))

    following : (x : π' (suc (suc (suc n))) (S₊∙ 7)) →
      isInKer boundary (fst (H h (suc n)) x)
    following x = cong (fst back) (F.Im-A→B⊂Ker-B→fib n _
      T.∣ fst (Source.down (suc n)) x , sym (Iso.ret (fst (Target.adj (suc n))) _) ∣₁)
      ∙ pres1 (snd back)
