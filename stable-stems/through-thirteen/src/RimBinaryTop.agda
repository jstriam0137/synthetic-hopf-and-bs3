{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module RimBinaryTop where

-- A map from the rim quotient Q to a 13-connected space sees
-- at most eight values in degree 16. The top comparison contributes
-- the second stem, after the two binary coordinates of the product.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.Equiv using (invEq; retEq)
open import Cubical.Foundations.Function using (_∘_)
open import Cubical.Data.Int.Base using (pos)
open import Cubical.HITs.Sn using (ptSn; sphereConnected)
open import Cubical.HITs.Susp using (Susp∙; Susp^'; north)
import Cubical.HITs.Pushout as P
import Cubical.HITs.PropositionalTruncation as T
import Cubical.HITs.SetTruncation as S
open import Cubical.Homotopy.Connected
open import Cubical.Homotopy.Group.Base using (π'; π'Gr; π'∘∙Hom)
open import Cubical.Algebra.Group.Morphisms using (IsGroupHom)
open import Cubical.Algebra.Group.MorphismProperties using (GroupEquiv→GroupHom)
open import Cubical.Algebra.Group.ZAction using (_ℤ[_]·_; homPresℤ·)
open import StemSeven.NineRunExcision using (up; compose; quotient; c-up; cf-up; move-exp)
open import StemSeven.PairCollapse using (module Under)
open import HopfKernel.AttachmentKernel using (post-surjective)
open import SecondStem using (second-stem)
open import StemSeven.Cyclic120 using (module Chart)
open import SuspendedClasses using (pointed; step)
open import QuaternionicAxes using (X; Y; b; y-connected; b-connected)
open import QuaternionicRim using (w; rim; rim-connected)
import FibreConeConnectivity
import FibreConeExcision as Ex
import RimSphere as R

open import Cubical.Foundations.Equiv using (invEquiv; _≃_)
open import Cubical.Data.Unit using (tt)
open import Cubical.HITs.Sn using (S₊∙)
open import Cubical.HITs.Susp using (suspFun; suspFunComp; suspFun∙)
import Cubical.HITs.Truncation as Tr
open import Cubical.Homotopy.Group.Base using (π'-comm; π'Iso; 1π')
open import Cubical.Algebra.Group.MorphismProperties using (compGroupHom; invGroupEquiv)
open import StemThree.FiniteFamilyBound
open import StemThree.BoundTransfers using (group-equiv-bound; image-precompose)
open import StemThree.GroupImageBound using (extension-from-lift)
open import SuspendedClasses using (normalize)
open import RimAxes using (Σ₈; lift₈)
import RimBinaryProduct
import RimBinaryAxes
import SyntheticGeometry.Cellular.HomotopyDimension as Dim

private
  module Cone = FibreConeConnectivity.For 2 7 (fst b) (pt Y) (fst rim)
    y-connected b-connected rim-connected

  Z = Σ₈ (P.cofib (fst w))
  V = π'Gr 16 (Σ₈ (typ Y))
  i : typ X → P.cofib (fst w)
  i = P.inr
  inc = π'∘∙Hom 16 (lift₈ i)
  post = π'∘∙Hom 16 (lift₈ Cone.map)
  bottom = π'∘∙Hom 16 (lift₈ (fst b))

  module E = Ex.Attachment 16 11 7 refl
    (c-up 8 4 (isConnectedPath 4 (sphereConnected 4) _ _)) (lift₈ i)
    (cf-up 8 0 i (λ _ → isConnectedZero _))

  collapse = π'∘∙Hom 16 E.j
  abstract
    top : ImageBound 2 (fst collapse)
    top = Tr.rec (isPropImageBound 2 (fst collapse))
      (λ p → source (group-equiv-bound (invGroupEquiv (π'Iso {A = E.Y} {B = S₊∙ 15} 16 (e , p)))
        (Chart.bound 1 _ (second-stem 11))))
      (fst (isConnectedPath 1 (isConnectedSubtr 2 14 (sphereConnected 15)) (fst e (pt E.Y)) (ptSn 15)))
      where
      e : typ E.Y ≃ typ (S₊∙ 15)
      e = quotient 8 i (Under.sphere (fst w))
      source : Bound 2 (π' 17 E.Y) → ImageBound 2 (fst collapse)
      source small l f = small l (fst collapse ∘ f)

    triangle : (x : π' 17 (Σ₈ (typ X))) → fst post (fst inc x) ≡ fst bottom x
    triangle = S.elim (λ _ → S.isSetPathImplicit) λ z →
      pointed (isConnectedSubtr 3 9 (c-up 8 4 y-connected)) _ _
        (cong (_∘ fst z) (sym (compose 8 Cone.map i)))


  module On {A : Pointed₀} (c : isConnected 15 (typ A)) (f : Σ₈ (typ Y) →∙ A) where
    g = π'∘∙Hom 16 f

    abstract
      low : RimBinaryAxes.Low g
      low a = S.elim (λ _ → S.isSetPathImplicit) λ z →
        T.rec (S.squash₂ _ _) (λ t → pointed (isConnectedSubtr 3 12 c)
          (f ∘∙ (a ∘∙ z)) (const∙ _ _) (funExt λ x → t (fst z x)))
          (Dim.sphere 11 (λ x → fst f (fst a x) ≡ pt A)
            (λ x → isConnectedPath 12 (isConnectedSubtr 13 2 c) _ _))

      image : ImageBound 8 (fst g)
      image = precompose-surjection (fst g) (fst post)
        (post-surjective 16 (lift₈ Cone.map) (cf-up 8 10 Cone.map Cone.map-connected))
        (extension-from-lift (compGroupHom post g) collapse {m = 2} {n = 4} (fst inc) top E.kernel
          (image-via (fst g ∘ fst post ∘ fst inc) (fst g ∘ fst bottom)
            (λ x → T.∣ x , cong (fst g) (sym (triangle x)) ∣₁)
            (RimBinaryProduct.With.bound (π'-comm 15 {A = A}) g low)))

module Into {C : Pointed₀} (c : isConnected 14 (typ C)) (h : R.Q →∙ C) where
  private
    ΣC = Susp∙ (typ C)
    ΣQ = Susp∙ (typ R.Q)
    con = isConnectedSusp 14 c
    e = step C 12 15 c (8 , refl)
    a = step R.Q 9 15 R.connected (2 , refl)
    b' = π'∘∙Hom 16 (suspFun∙ (fst h))

    abstract
      natural : (x : π' 16 R.Q) →
        fst b' (fst (fst a) x) ≡ fst (fst e) (fst (π'∘∙Hom 15 h) x)
      natural = S.elim (λ _ → S.isSetPathImplicit) λ v →
        cong S.∣_∣₂ (cong (suspFun∙ (fst h) ∘∙_) (sym (normalize 15 v)))
        ∙ pointed (isConnectedSubtr 3 12 con) _ _ (sym (suspFunComp (fst h) (fst v)))
        ∙ cong S.∣_∣₂ (normalize 15 (h ∘∙ v))

      upstairs : ImageBound 8 (fst b')
      upstairs = Tr.rec (isPropImageBound 8 (fst b')) move
        (fst (isConnectedPath 1 (isConnectedSubtr 2 10 (isConnectedSusp 11 R.connected))
          (invEq R.quotient north) north))
        where
        move : invEq R.quotient north ≡ north → ImageBound 8 (fst b')
        move p = precompose-surjection (fst b') (fst (π'∘∙Hom 16 k))
          (post-surjective 16 k (isEquiv→isConnected _ (snd (invEquiv R.quotient)) 18))
          (image-via (fst b' ∘ fst (π'∘∙Hom 16 k)) (fst (π'∘∙Hom 16 t))
            (λ x → T.∣ x , compare x ∣₁) (On.image con t))
          where
          k : Σ₈ (typ Y) →∙ ΣQ
          k = invEq R.quotient , p
          t : Σ₈ (typ Y) →∙ ΣC
          t = suspFun∙ (fst h) ∘∙ k
          compare : (x : fst V) → fst (π'∘∙Hom 16 t) x ≡ fst b' (fst (π'∘∙Hom 16 k) x)
          compare = S.elim (λ _ → S.isSetPathImplicit) λ u → cong S.∣_∣₂ (∘∙-assoc (suspFun∙ (fst h)) k u)

  abstract
    bound : ImageBound 8 (fst (π'∘∙Hom 15 h))
    bound = image-via (fst (π'∘∙Hom 15 h)) (invEq (fst e) ∘ fst b')
      (λ x → T.∣ fst (fst a) x , cong (invEq (fst e)) (natural x) ∙ retEq (fst e) _ ∣₁)
      (image-postcompose (fst b') (invEq (fst e)) upstairs)
