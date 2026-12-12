{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module StemSeven.JamesInteger where

-- The relative bottom collapse in the fibre of J₂(S⁴) → S⁸
-- gives a single integer in dimension eleven.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.Function using (_∘_)
open import Cubical.Foundations.GroupoidLaws using (lUnit; rUnit; cong-∙; rCancel)
open import Cubical.Foundations.Equiv using (invEq; retEq; secEq)
open import Cubical.Data.Int using (ℤ; pos)
open import Cubical.Data.Sigma using (ΣPathP)
open import Cubical.Data.Unit using (tt)
open import Cubical.HITs.Sn using (S₊; S₊∙; ptSn)
open import Cubical.HITs.Susp using (north; south; merid)
import Cubical.HITs.Pushout as P
import Cubical.HITs.PropositionalTruncation as PT
import Cubical.HITs.SetTruncation as ST
open import Cubical.Homotopy.Group.Base
open import Cubical.Homotopy.Connected using (isConnectedFunSubtr)
open import Cubical.Algebra.Group.Base using (GroupStr)
open import Cubical.Algebra.Group.Morphisms
open import Cubical.Algebra.Group.MorphismProperties
open import Cubical.Algebra.Group.Instances.Int using (ℤGroup)
open import HopfKernel.AttachmentKernel using (post-injective)
open import HopfStable.PositiveHopf using (degree-basis; degree-basis-at-one)
import StemSeven.JamesTop as T
import StemSeven.JamesBottomLift as J
import StemSeven.JamesBottomCollapse as B
import StemSeven.JamesBottomCover as K
import StemSeven.JamesResidual as R

G = π'Gr 10 J.Q.fib
U = π'Gr 10 B.C
u : fst U
u = ST.∣ K.spherical-cover ∣₂

private
  bij : BijectionIso (π'Gr 10 (S₊∙ 11)) U
  BijectionIso.fun bij = π'∘∙Hom 10 K.spherical-cover
  BijectionIso.inj bij = post-injective 10 K.spherical-cover
    (isConnectedFunSubtr 13 1 _ K.cover-connected)
  BijectionIso.surj bij = K.cover-onto
  basis : GroupEquiv ℤGroup U
  basis = compGroupEquiv (degree-basis 10) (BijectionIsoToGroupEquiv bij)

degree : GroupEquiv U ℤGroup
degree = invGroupEquiv basis

abstract
  normalized : fst (fst degree) u ≡ pos 1
  normalized = cong (invEq (fst basis))
    (sym (cong (fst (π'∘∙Hom 10 K.spherical-cover)) (degree-basis-at-one 10)
      ∙ cong ST.∣_∣₂ (∘∙-idˡ K.spherical-cover))) ∙ retEq (fst basis) (pos 1)

axis = B.L.A→B 10
bottom = B.B.A→B 10
number = compGroupHom axis (GroupEquiv→GroupHom degree)
project : J.Q.fib →∙ T.J₂.stage
project = fst , snd T.J₂.bottom
project-hom = π'∘∙Hom 10 project
word = compGroupHom project-hom T.Real.realize
output = compGroupHom project-hom T.image

private
  open IsGroupHom
  open T.J₂ using (stage)
  module M = GroupStr (snd R.C.Q)

  -- The two collapse maps differ by exchanging the poles.  Adjust
  -- the base path once to compare their pointed homotopy fibres.
  swap : S₊ 8 → S₊ 8
  swap north = south
  swap south = north
  swap (merid x i) = merid x (~ i)

  agree : (v : fst stage) → fst J.collapse v ≡ swap (fst T.collapse v)
  agree (P.inl tt) = refl
  agree (P.inr x) = refl
  agree (P.push j i) = refl

  k : Path (S₊ 8) south north
  k = sym (merid (ptSn 7))

  convert : fst T.Top.fib → fst J.Q.fib
  convert (v , p) = v , agree v ∙ (cong swap p ∙ k)

  p₀ : Path (fst J.Q.fib) (convert (pt T.Top.fib)) (P.inl tt , k)
  p₀ = ΣPathP (refl , (sym (lUnit _) ∙ sym (lUnit _)))

  p₁ : Path (fst J.Q.fib) (P.inl tt , k) (pt J.Q.fib)
  p₁ i = snd T.J₂.bottom (~ i) , λ j → merid (ptSn 7) (~ (i ∨ j))

  change : T.Top.fib →∙ J.Q.fib
  change = convert , p₀ ∙ p₁

  triangle : project ∘∙ change ≡ (fst , refl)
  triangle = ΣPathP (refl ,
    (cong (_∙ snd project) (cong-∙ fst p₀ p₁ ∙ sym (lUnit _))
      ∙ rCancel (sym (snd project))))

  abstract
    commutes : (x : π' 11 T.Top.fib)
      → fst project-hom (fst (π'∘∙Hom 10 change) x) ≡ fst T.axis x
    commutes = ST.elim (λ _ → ST.isSetPathImplicit) λ f →
      cong ST.∣_∣₂ (sym (∘∙-assoc project change f) ∙ cong (_∘∙ f) triangle)

    on-bottom : (x : π' 11 (S₊∙ 4))
      → fst project-hom (fst bottom x) ≡ fst (T.J₂.Q.A→B 10) x
    on-bottom = ST.elim (λ _ → ST.isSetPathImplicit) λ f →
      cong ST.∣_∣₂ (sym (∘∙-assoc project J.bottom f) ∙ cong (_∘∙ f)
        (ΣPathP (refl , sym (lUnit _))))

abstract
  exact : (v : fst G) → isInKer number v → isInIm bottom v
  exact v p = B.zero→bottom v (sym (retEq (fst degree) (fst axis v))
    ∙ cong (invEq (fst degree)) (p ∙ sym (pres1 (snd degree))) ∙ retEq (fst degree) (1π' 11))

  vanishes : (v : fst G) → isInIm bottom v → isInKer number v
  vanishes v p = cong (fst (fst degree)) (B.bottom→zero v p) ∙ pres1 (snd degree)

  number-zero : (v : fst G) → isInKer number v → isInKer output v
  number-zero v p = PT.rec (M.is-set _ _)
    (λ { (x , q) → cong (fst output) (sym q) ∙ cong (fst R.residual)
      (cong (fst T.Real.realize) (on-bottom x) ∙ T.Real.realize-bottom x)
      ∙ R.C.kills (fst R.triple x) PT.∣ x , refl ∣₁ }) (exact v p)

  bridge : ((v : fst G) → isInKer output v) → T.FibreDescent
  bridge kill x = cong (fst T.image) (sym (commutes x)) ∙ kill (fst (π'∘∙Hom 10 change) x)
