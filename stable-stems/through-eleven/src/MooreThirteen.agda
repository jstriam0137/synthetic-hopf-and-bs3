{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module MooreThirteen where

-- The two exactness tests needed at the bottom and top of the
-- degree-three Moore space.  Indices here refer to actual spheres.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.Function using (_∘_)
open import Cubical.Foundations.GroupoidLaws using (rUnit)
open import Cubical.Data.Nat using (ℕ; suc; _+_)
open import Cubical.Data.Unit using (tt)
open import Cubical.Data.Int.Base using (pos)
open import Cubical.HITs.Sn using (S₊; S₊∙; ptSn; sphereConnected)
open import Cubical.HITs.Susp using (north; south; merid; suspFun)
import Cubical.HITs.Pushout as P
import Cubical.HITs.PropositionalTruncation as T
import Cubical.HITs.SetTruncation as ST
open import Cubical.Homotopy.Connected
open import Cubical.Homotopy.Group.Base using (π'Gr; π'∘∙Hom; 1π')
open import Cubical.Algebra.Group.Morphisms using (IsGroupHom; isInKer; isInIm)
open import Cubical.Algebra.Group.ZAction using (_ℤ[_]·_; homPresℤ·)
open import HigherStems.ScalarComposition using (degree; source-degree)
open import SuspendedClasses using (pointed)
open import StemSeven.CellCollapse using (collapse)
import FibreConeExcision as Ex
open ST using (∣_∣₂)

d = degree 12 3
M = P.cofib∙ (fst d)
G = π'Gr 23 (S₊∙ 13)
Z = π'Gr 23 M

private
  c : isConnectedFun 13 (fst d)
  c = isConnectedFunCancel' (fst d) (λ _ → tt) 13
    (isConnected→isConnectedFun _ (sphereConnected 13))
    (isConnected→isConnectedFun _ (isConnectedSubtr 13 1 (sphereConnected 13)))
  module E = Ex.Attachment 23 13 12 refl (sphereConnected 13) d c

inc : S₊∙ 13 →∙ M
inc = E.j
q : M →∙ S₊∙ 14
q = collapse , refl

connected : isConnected 14 (typ M)
connected = isConnectedCofib 12 {f = fst d} c

low : isConnected 3 (typ M)
low = isConnectedSubtr 3 11 connected

abstract
  killed : ∣ inc ∘∙ d ∣₂ ≡ 1π' 13
  killed = pointed low _ _ (funExt (λ x → sym (P.push x)))

  exact : (x : fst G) → isInKer (π'∘∙Hom 23 inc) x → isInIm (π'∘∙Hom 23 d) x
  exact = E.kernel

module Top (n b l : ℕ) (p : 13 + b ≡ suc n + 1) (r : l + suc b ≡ 14) where
  private
    module A = Ex.Attachment n 13 b p (sphereConnected 13) inc
      (isConnectedFunSubtr (suc b) l _ (subst (λ k → isConnectedFun k (fst inc)) (sym r)
        (inrConnected 14 (λ _ → tt) (fst d) (isConnected→isConnectedFun 14 (sphereConnected 13)))
        ))
    k : S₊∙ 14 →∙ A.Y
    fst k north = P.inr (P.inl tt)
    fst k south = P.inl tt
    fst k (merid a i) = (cong (fst A.j) (P.push a) ∙ sym (P.push (fst d a))) i
    snd k = snd A.j

    move : (x : typ M) → fst A.j x ≡ fst k (fst q x)
    move (P.inl _) = refl
    move (P.inr x) = sym (P.push x)
    move (P.push a i) j = compPath-filler (cong (fst A.j) (P.push a)) (sym (P.push (fst d a))) j i

    shift : (x : fst (π'Gr n M)) → fst (π'∘∙Hom n A.j) x ≡
      fst (π'∘∙Hom n k) (fst (π'∘∙Hom n q) x)
    shift = ST.elim (λ _ → ST.isSetPathImplicit) λ u → pointed
      (isConnectedSubtr 3 12 (isConnectedCofib 13 {f = fst inc}
        (inrConnected 14 (λ _ → tt) (fst d) (isConnected→isConnectedFun 14 (sphereConnected 13)))))
      _ _ (funExt (move ∘ fst u))
  abstract
    kernel : (x : fst (π'Gr n M)) → isInKer (π'∘∙Hom n q) x → isInIm (π'∘∙Hom n inc) x
    kernel x h = A.kernel x (shift x ∙ cong (fst (π'∘∙Hom n k)) h
      ∙ IsGroupHom.pres1 (snd (π'∘∙Hom n k)))
