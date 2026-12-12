{-# OPTIONS --safe --cubical --guardedness --lossy-unification #-}
module StemSeven.JamesBottomAxes where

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
import StemSeven.JamesBottomLift as J
import StemSeven.JamesBottomCollapse as Relative

K = Join.join (S₊ 3) (S₊ 3)
k₀ = Iso.inv (IsoSphereJoin 3 3) (pt (S₊∙ 7))
K∙ : Pointed₀
K∙ = K , k₀
South = Path (S₊ 8) south north
North = Path (S₊ 8) north north
s₀ : South
s₀ = sym (merid (join→Sphere 3 3 k₀))
South∙ : Pointed₀
South∙ = South , s₀

private
  term : K → Unit
  term _ = tt
  att : K → S₊ 4
  att = fold⋁ ∘ J.J₂.W
  D : typ J.stage → Type₀
  D x = fst J.collapse x ≡ north

left : K × South → Unit × South
left = P.PushoutΣL term att D
right : K × South → S₊ 4 × North
right = P.PushoutΣR term att D

Full = P.Pushout left right
flatten : typ J.Q.fib ≃ Full
flatten = P.ΣPushout≃PushoutΣ term att D

-- The clutch along a vertex of S³*S³ prepends its dot's meridian.
clutch : (k : K) (p : South) → snd (right (k , p)) ≡ merid (join→Sphere 3 3 k) ∙ p
clutch k p = substInPathsR (sym (merid (join→Sphere 3 3 k))) p

Axes = K∙ ⋁ South∙
axes : Axes → K × South
axes = ⋁↪ {A = K∙} {B = South∙}

axis-cover : isConnectedFun 14 axes
axis-cover = isConnected⋁↪ {A = K∙} {B = South∙} {n = 6} {m = 6}
  (isConnectedRetractFromIso 8 (IsoSphereJoin 3 3) (sphereConnected 7))
  (isConnectedPath 8 {A = S₊ 8} (sphereConnected 8) south north)

Model = P.Pushout (left ∘ axes) (right ∘ axes)
embed = P.Pushout→ (left ∘ axes) (right ∘ axes) left right axes (idfun _) (idfun _) refl refl

to-fibre : Model → typ J.Q.fib
to-fibre = invEq flatten ∘ embed

private
  embed-connected : isConnectedFun 15 embed
  embed-connected = isConnectedPushout→ (left ∘ axes) (right ∘ axes) left right axes
    (idfun _) (idfun _) refl refl 14 axis-cover isConnectedId isConnectedId

  covered : isConnectedFun 15 to-fibre
  covered = isConnectedComp (invEq flatten) embed 15
    (isEquiv→isConnected _ (snd (invEquiv flatten)) 15) embed-connected

  base : S₊ 4 → Model
  base x = P.inr (x , refl)
  compare-bottom : to-fibre ∘ base ≡ fst J.bottom
  compare-bottom = funExt λ x → retEq flatten (fst J.bottom x)

Reduced : Pointed₀
Reduced = P.cofib∙ base

cover : Reduced →∙ Relative.C
fst cover = P.Pushout→ (λ _ → tt) base (λ _ → tt) (fst J.bottom)
  (idfun _) (idfun _) to-fibre refl compare-bottom
snd cover = refl

cover-connected : isConnectedFun 15 (fst cover)
cover-connected = isConnectedPushout→ (λ _ → tt) base (λ _ → tt) (fst J.bottom)
  (idfun _) (idfun _) to-fibre refl compare-bottom 14 isConnectedId isConnectedId covered

cover-onto : isSurjective (π'∘∙Hom 10 cover)
cover-onto = post-surjective {A = Reduced} {B = Relative.C} 10 cover
  (isConnectedFunSubtr 12 3 (fst cover) cover-connected)
