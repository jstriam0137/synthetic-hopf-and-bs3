{-# OPTIONS --safe --cubical --guardedness --lossy-unification #-}
module RelativeBottomAxes where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.Function using (_∘_; idfun)
open import Cubical.Foundations.Equiv
open import Cubical.Foundations.Isomorphism using (Iso)
open import Cubical.Foundations.Transport using (substInPathsR)
open import Cubical.Data.Unit using (Unit; tt)
open import Cubical.Data.Sigma using (_×_)
open import Cubical.HITs.Sn using (S₊; S₊∙; sphereConnected)
open import Cubical.HITs.Sn.Multiplication using (IsoSphereJoin; join→Sphere)
open import Cubical.HITs.Susp using (north; south; merid)
import Cubical.HITs.Join as Join
import Cubical.HITs.Pushout as P
open import Cubical.HITs.Wedge using (_⋁_; ⋁↪; fold⋁)
open import Cubical.Homotopy.BlakersMassey using (isConnected⋁↪)
open import Cubical.Homotopy.Connected
open import Cubical.Homotopy.Group.Base using (π'∘∙Hom)
open import Cubical.Algebra.Group.Morphisms using (isSurjective)
open import HopfKernel.AttachmentKernel using (post-surjective)
import JamesRimPrimaryLift as J
import RelativeBottomCollapse as Relative

K = Join.join (S₊ 1) (S₊ 1)
k₀ = Iso.inv (IsoSphereJoin 1 1) (pt (S₊∙ 3))
K∙ : Pointed₀
K∙ = K , k₀
South = Path (S₊ 4) south north
North = Path (S₊ 4) north north
s₀ : South
s₀ = sym (merid (join→Sphere 1 1 k₀))
South∙ : Pointed₀
South∙ = South , s₀

private
  term : K → Unit
  term _ = tt
  att : K → S₊ 2
  att = fold⋁ ∘ J.J₂.W
  D : typ J.stage → Type₀
  D x = fst J.collapse x ≡ north

left : K × South → Unit × South
left = P.PushoutΣL term att D
right : K × South → S₊ 2 × North
right = P.PushoutΣR term att D

Full = P.Pushout left right
flatten : typ J.Q.fib ≃ Full
flatten = P.ΣPushout≃PushoutΣ term att D

-- The clutch along a vertex of S¹*S¹ prepends its dot's meridian.
clutch : (k : K) (p : South) → snd (right (k , p)) ≡ merid (join→Sphere 1 1 k) ∙ p
clutch k p = substInPathsR (sym (merid (join→Sphere 1 1 k))) p

Axes = K∙ ⋁ South∙
axes : Axes → K × South
axes = ⋁↪ {A = K∙} {B = South∙}

axis-cover : isConnectedFun 6 axes
axis-cover = isConnected⋁↪ {A = K∙} {B = South∙} {n = 2} {m = 2}
  (isConnectedRetractFromIso 4 (IsoSphereJoin 1 1) (sphereConnected 3))
  (isConnectedPath 4 {A = S₊ 4} (sphereConnected 4) south north)

Model = P.Pushout (left ∘ axes) (right ∘ axes)
embed = P.Pushout→ (left ∘ axes) (right ∘ axes) left right axes (idfun _) (idfun _) refl refl

to-fibre : Model → typ J.Q.fib
to-fibre = invEq flatten ∘ embed

private
  embed-connected : isConnectedFun 7 embed
  embed-connected = isConnectedPushout→ (left ∘ axes) (right ∘ axes) left right axes
    (idfun _) (idfun _) refl refl 6 axis-cover isConnectedId isConnectedId

  covered : isConnectedFun 7 to-fibre
  covered = isConnectedComp (invEq flatten) embed 7
    (isEquiv→isConnected _ (snd (invEquiv flatten)) 7) embed-connected

  base : S₊ 2 → Model
  base x = P.inr (x , refl)
  compare-bottom : to-fibre ∘ base ≡ fst J.bottom
  compare-bottom = funExt λ x → retEq flatten (fst J.bottom x)

Reduced : Pointed₀
Reduced = P.cofib∙ base

cover : Reduced →∙ Relative.C
fst cover = P.Pushout→ (λ _ → tt) base (λ _ → tt) (fst J.bottom)
  (idfun _) (idfun _) to-fibre refl compare-bottom
snd cover = refl

cover-connected : isConnectedFun 7 (fst cover)
cover-connected = isConnectedPushout→ (λ _ → tt) base (λ _ → tt) (fst J.bottom)
  (idfun _) (idfun _) to-fibre refl compare-bottom 6 isConnectedId isConnectedId covered

cover-onto : isSurjective (π'∘∙Hom 4 cover)
cover-onto = post-surjective {A = Reduced} {B = Relative.C} 4 cover
  (isConnectedFunSubtr 6 1 (fst cover) cover-connected)
