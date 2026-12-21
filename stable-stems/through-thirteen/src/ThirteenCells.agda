{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module ThirteenCells where

-- Exactness on both sides of the inclusion of the bottom cell.
-- We keep the attaching map arbitrary until the final specialization.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.HLevels using (isPropΠ)
open import Cubical.Foundations.Univalence using (hPropExt)
open import Cubical.Data.Unit using (tt)
open import Cubical.HITs.Sn using (S₊∙; sphereConnected)
import Cubical.HITs.Pushout as P
import Cubical.HITs.PropositionalTruncation as T
import Cubical.HITs.SetTruncation as ST
open import Cubical.Homotopy.Connected
open import Cubical.Homotopy.Group.Base using (π'Gr; π'∘∙Hom)
open import Cubical.Algebra.Group.Base using (GroupStr)
open import Cubical.Algebra.Group.Morphisms using
  (isInKer; isInIm; isInjective; GroupHom)
open import SuspendedClasses using (pointed)
open import LowProducts using (ν)
open import ThirteenJames using (Stable)
open import TenthSuspensions using (A)
import FibreConeExcision as Ex

module At (f : S₊∙ 18 →∙ S₊∙ 15) where
  private
    c : isConnectedFun 12 (fst f)
    c = isConnectedFunCancel' (fst f) (λ _ → tt) 12
      (isConnected→isConnectedFun _ (isConnectedSubtr 13 3 (sphereConnected 15)))
      (isConnected→isConnectedFun _ (isConnectedSubtr 12 7 (sphereConnected 18)))
    module E = Ex.Attachment 27 18 11 refl (sphereConnected 18) f c
    module Y = GroupStr (snd (π'Gr 27 E.Y))

  Cν = E.Y
  inc : S₊∙ 15 →∙ Cν
  inc = E.j
  bottom : GroupHom Stable (π'Gr 27 Cν)
  bottom = π'∘∙Hom 27 inc

  private
    opaque
      connected : isConnected 3 (typ Cν)
      connected = isConnectedSubtr 3 10 (isConnectedCofib 11 {f = fst f} c)

      kill : (x : fst (A 18)) → isInKer bottom (fst (π'∘∙Hom 27 f) x)
      kill = ST.elim (λ _ → ST.isSetPathImplicit) λ g →
        pointed connected _ _ (funExt λ z → sym (P.push (fst g z)))

  opaque
    hit : (x : fst Stable) → isInKer bottom x → isInIm (π'∘∙Hom 27 f) x
    hit = E.kernel

    composite : (x : fst (A 18)) → isInKer bottom (fst (π'∘∙Hom 27 f) x)
    composite = kill
  Zero = (x : fst Stable) → isInKer bottom x

  -- Equivalently, test injectivity into the ninth stem by collapsing
  -- the bottom cell. The two exactness statements use different
  -- connectivity estimates, both in the Blakers–Massey range.
  open import Cubical.HITs.Susp using (north; south; merid)
  open import Cubical.Foundations.Function using (_∘_)
  open import Cubical.Algebra.Group.Morphisms using (IsGroupHom)
  open import StemSeven.CellCollapse using (collapse)

  q : Cν →∙ S₊∙ 19
  q = collapse , refl
  top = π'∘∙Hom 27 q

  private
    c-inc : isConnectedFun 15 (fst inc)
    c-inc = inrConnected 15 (λ _ → tt) (fst f)
      (isConnected→isConnectedFun 15 (isConnectedSubtr 15 4 (sphereConnected 18)))
    module F = Ex.Attachment 27 15 14 refl (sphereConnected 15) inc c-inc
    k : S₊∙ 19 →∙ F.Y
    fst k north = P.inr (P.inl tt)
    fst k south = P.inl tt
    fst k (merid a i) = (cong (fst F.j) (P.push a) ∙ sym (P.push (fst f a))) i
    snd k = snd F.j

    move : (x : typ Cν) → fst F.j x ≡ fst k (fst q x)
    move (P.inl _) = refl
    move (P.inr x) = sym (P.push x)
    move (P.push a i) j = compPath-filler (cong (fst F.j) (P.push a)) (sym (P.push (fst f a))) j i

    opaque
      compare : (x : fst (π'Gr 27 Cν)) → fst (π'∘∙Hom 27 F.j) x ≡ fst (π'∘∙Hom 27 k) (fst top x)
      compare = ST.elim (λ _ → ST.isSetPathImplicit) λ u → pointed
        (isConnectedSubtr 3 13 (isConnectedCofib 14 {f = fst inc} c-inc))
        _ _ (funExt (move ∘ fst u))

      onward : (x : fst Stable) → isInKer top (fst bottom x)
      onward = ST.elim (λ _ → ST.isSetPathImplicit) λ g →
        pointed (isConnectedSubtr 3 17 (sphereConnected 19)) _ _ (funExt λ _ → sym (merid (pt (S₊∙ 18))))

  opaque
    top-kernel : (x : fst (π'Gr 27 Cν)) → isInKer top x → isInIm bottom x
    top-kernel x p = F.kernel x (compare x ∙ cong (fst (π'∘∙Hom 27 k)) p
      ∙ IsGroupHom.pres1 (snd (π'∘∙Hom 27 k)))

    top-test : Zero ≡ isInjective top
    top-test = hPropExt (isPropΠ λ _ → Y.is-set _ _) (isPropΠ λ x → isPropΠ λ _ → Y.is-set x _)
      (λ z x p → T.rec (Y.is-set _ _) (λ { (v , t) → sym t ∙ z v }) (top-kernel x p))
      (λ f x → f (fst bottom x) (onward x))

open At (ν 10) public
