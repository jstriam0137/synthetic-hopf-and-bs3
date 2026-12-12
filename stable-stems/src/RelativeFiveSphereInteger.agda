{-# OPTIONS --safe --cubical --guardedness --lossy-unification #-}
module RelativeFiveSphereInteger where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.Function using (_∘_; idfun)
open import Cubical.Foundations.Equiv
open import Cubical.Foundations.Isomorphism using (Iso; isoToEquiv)
open import Cubical.Data.Unit using (Unit; tt)
open import Cubical.HITs.Sn using (S₊; S₊∙; ptSn; sphereConnected)
open import Cubical.HITs.Sn.Multiplication using (IsoSphereJoin)
open import Cubical.HITs.Susp using (north; merid; suspFun; Susp∙; toSuspPointed)
import Cubical.HITs.Pushout as P
open import Cubical.Homotopy.Connected
open import Cubical.Homotopy.Freudenthal using (isConnectedσ)
open import Cubical.Homotopy.Group.Base using (π'Gr; π'Iso; π'∘∙Hom)
open import Cubical.Homotopy.Group.PinSn using (πₙ'Sⁿ≅ℤ)
import Cubical.Algebra.Group.Base
open import Cubical.Algebra.Group.Morphisms
open import Cubical.Algebra.Group.MorphismProperties
open import Cubical.Algebra.Group.Instances.Int using (ℤGroup)
open import HopfKernel.AttachmentKernel using (post-injective; post-surjective)
open import HalfSmashAxisHomotopy using (horizontal)
import RelativeBottomCollapse as R
import RelativeBottomAxes as A
import RelativeBottomAxisCancellation as C
import RelativeAxisSmash as Smash
import SmashTwoSuspensions as Sus

private
  term : {X : Type₀} → X → Unit
  term _ = tt
  L : Pointed₀
  L = A.North , refl
  module D = Smash.Axes (S₊∙ 2) L
  chart = IsoSphereJoin 1 1
  j = Iso.fun chart
  k = Iso.inv chart
  attach = C.inc C.bottom ∘ C.horizontal
  loop : A.K → A.North
  loop x = snd (C.horizontal x)
  σ = fst (toSuspPointed (S₊∙ 3))
  meridian : (x : A.K) → loop x ≡ σ (j x)
  meridian x = A.clutch x A.s₀
  a = fst ∘ C.horizontal ∘ k
  b = loop ∘ k
  bp : b (ptSn 3) ≡ refl
  bp = meridian A.k₀ ∙ snd (toSuspPointed (S₊∙ 3))
  pure : attach ≡ D.vertical ∘ loop
  pure = funExt λ x → cong attach (sym (Iso.ret chart x))
    ∙ (λ i → horizontal L a b bp i (j x)) ∙ cong (D.vertical ∘ loop) (Iso.ret chart x)

  conn-σ : isConnectedFun 6 σ
  conn-σ = isConnectedσ 2 {A = S₊∙ 3} (sphereConnected 3)
  conn-loop : isConnectedFun 6 loop
  conn-loop = subst (isConnectedFun 6) (sym (funExt meridian))
    (isConnectedComp σ j 6 conn-σ (isEquiv→isConnected j (snd (isoToEquiv chart)) 6))

  Core : Pointed₀
  Core = typ C.OneCone , P.inr (P.inl tt)
  Double : Pointed₀
  Double = D.Double , P.inr (P.inl tt)

  enlarge : Core →∙ Double
  fst enlarge = P.Pushout→ term attach term D.vertical loop (idfun _) (idfun _) refl pure
  snd enlarge = refl
  enlarge-connected : isConnectedFun 7 (fst enlarge)
  enlarge-connected = isConnectedPushout→ term attach term D.vertical loop (idfun _) (idfun _) refl pure
    6 conn-loop isConnectedId isConnectedId

  core→U : Core →∙ R.C
  fst core→U = fst A.cover ∘ fst C.to-axes
  snd core→U = refl
  core-connected : isConnectedFun 7 (fst core→U)
  core-connected = isConnectedComp (fst A.cover) (fst C.to-axes) 7 A.cover-connected
    (isEquiv→isConnected _ (snd C.to-axes) 7)

  Σ²L = Susp∙ (typ (Susp∙ (typ L)))
  coord : Double ≃∙ Σ²L
  fst coord = compEquiv D.double≃smash (isoToEquiv (Sus.For.two L))
  snd coord = cong (fst (fst coord)) D.inner→outer ∙ Sus.For.point L

  twice : S₊∙ 5 →∙ Σ²L
  twice = suspFun (suspFun σ) , refl
  twice-connected : isConnectedFun 7 (fst twice)
  twice-connected = isConnectedFunSubtr 7 1 (fst twice)
    (isConnectedSuspFun (suspFun σ) 7 (isConnectedSuspFun σ 6 conn-σ))

  abstract
    at-five : {X Y : Pointed₀} (f : X →∙ Y) → isConnectedFun 7 (fst f)
      → GroupEquiv (π'Gr 4 X) (π'Gr 4 Y)
    at-five {X} {Y} f c = BijectionIsoToGroupEquiv bij
      where
      bij : BijectionIso (π'Gr 4 X) (π'Gr 4 Y)
      BijectionIso.fun bij = π'∘∙Hom {A = X} {B = Y} 4 f
      BijectionIso.inj bij = post-injective {A = X} {B = Y} 4 f c
      BijectionIso.surj bij = post-surjective {A = X} {B = Y} 4 f (isConnectedFunSubtr 6 1 (fst f) c)

-- The connectivity of the meridian rises by one when its source is
-- coned off. Comparing both sides with S²∧ΩS⁴ retains injectivity at π₅.
abstract
  relative-coordinate : GroupEquiv (π'Gr 4 R.C) ℤGroup
  relative-coordinate = compGroupEquiv (invGroupEquiv (at-five core→U core-connected))
    (compGroupEquiv (at-five enlarge enlarge-connected)
      (compGroupEquiv (π'Iso 4 coord) (compGroupEquiv (invGroupEquiv (at-five twice twice-connected))
        (GroupIso→GroupEquiv (πₙ'Sⁿ≅ℤ 4)))))
