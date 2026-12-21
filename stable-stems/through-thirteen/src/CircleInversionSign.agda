{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module CircleInversionSign where

-- Loop inversion changes the sign of evaluation after suspension.
-- The inner and outer reversals agree on the two-dimensional face.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Function using (_∘_)
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.Path using (sym≡cong-sym)
open import Cubical.Foundations.GroupoidLaws using (rUnit; rCancel; cong-∙)
open import Cubical.Data.Int.Base using (negsuc)
open import Cubical.HITs.Sn using (S₊; S₊∙; σS; sphereConnected)
open import Cubical.HITs.Susp using (Susp; north; south; merid; suspFun; suspFunComp; Susp∙; Susp^')
import Cubical.HITs.SetTruncation as ST
open import Cubical.Homotopy.Connected using (isConnectedSubtr)
open import Cubical.Homotopy.Group.Base using (π'; π'Gr; π'∘∙Hom)
open import Cubical.Algebra.Group.Base using (GroupStr)
open import StemSeven.ProjectiveExtension using (L)
open import StemSeven.NineRunExcision using (up; compose)
open import GridSphereReflection using (reflection; reflection-is-negative-id)
import SuspensionComposition as E
import MooreIncidence
import SuspendedClasses

eval : Susp L → S₊ 3
eval north = north
eval south = north
eval (merid u i) = u i

private
  reverse : {X : Type₀} {e : X} (v : e ≡ e) → refl ≡ v →
    Σ[ u ∈ (v ≡ sym v) ] ((q : v ≡ v) → PathP (λ i → u i ≡ u i) (sym q) (cong sym q))
  reverse {e = e} v = J {x = refl {x = e}} (λ v _ →
    Σ[ u ∈ (v ≡ sym v) ] ((q : v ≡ v) → PathP (λ i → u i ≡ u i) (sym q) (cong sym q)))
    (refl , sym≡cong-sym)

  module With {X : Type₀} (g : X → L) where
    e = eval ∘ suspFun g
    r = eval ∘ suspFun (sym ∘ g)

    paths : (x : Susp X) → σS (r x) ≡ sym (σS (e x))
    paths north = fst (reverse _ (sym (rCancel (merid (north {A = S₊ 2})))))
    paths south = paths north
    paths (merid x i) j = snd (reverse _ (sym (rCancel (merid (north {A = S₊ 2})))))
      (cong σS (g x)) j i

    shifted : suspFun r ≡ fst reflection ∘ suspFun e
    shifted = first ∙ second
      where
      norm : Susp (Susp X) → S₊ 4
      norm north = north
      norm south = north
      norm (merid x i) = σS (r x) i
      first : suspFun r ≡ norm
      first k north = north
      first k south = merid north (~ k)
      first k (merid x i) = compPath-filler (merid (r x)) (sym (merid north)) k i
      second : norm ≡ fst reflection ∘ suspFun e
      second k north = north
      second k south = north
      second k (merid x i) = paths x k i

  A = S₊∙ 15
  G = π'Gr 27 A
  module V = GroupStr (snd G)
  negative : A →∙ A
  negative = up 11 (fst reflection) , refl
  abstract
    sign : (x : fst G) → fst (π'∘∙Hom 27 negative) x ≡ V.inv x
    sign = MooreIncidence.Action.scale 13 26 (0 , refl) {k = 1} negative
      (negsuc 0 , refl , E.Degree.preserves 3 11 reflection (negsuc 0)
        (cong ST.∣_∣₂ reflection-is-negative-id))

module On {X : Type₀} (g : X → L) (h : X → X) (p : g ∘ h ≡ sym ∘ g) where
  S = Susp∙ (Susp^' 12 X)
  f : S →∙ A
  f = up 12 (eval ∘ suspFun g) , refl
  H : S →∙ S
  H = up 13 h , refl
  abstract
    reflected : fst f ∘ fst H ≡ fst negative ∘ fst f
    reflected = sym (compose 12 (eval ∘ suspFun g) (suspFun h))
      ∙ cong (λ z → up 12 (eval ∘ z)) (sym (suspFunComp g h) ∙ cong suspFun p)
      ∙ cong (up 11) (With.shifted g) ∙ compose 11 (fst reflection) (suspFun (eval ∘ suspFun g))

    opposite : (x : π' 28 S) →
      fst (π'∘∙Hom 27 f) (fst (π'∘∙Hom 27 H) x) ≡ V.inv (fst (π'∘∙Hom 27 f) x)
    opposite = ST.elim (λ _ → ST.isSetPathImplicit) λ u →
      SuspendedClasses.pointed (isConnectedSubtr 3 13 (sphereConnected 15))
        (f ∘∙ (H ∘∙ u)) (negative ∘∙ (f ∘∙ u)) (cong (_∘ fst u) reflected)
      ∙ sign ST.∣ f ∘∙ u ∣₂
