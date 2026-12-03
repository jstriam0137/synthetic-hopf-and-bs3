{-# OPTIONS --safe --cubical --guardedness --lossy-unification #-}
module HopfInvariantOne.Geometry.ColoredJoinRadialCoefficients where

open import Cubical.Foundations.Prelude
open import Cubical.Homotopy.Loopspace using (Ω)
open import Cubical.Foundations.HLevels using (isProp→isSet)
open import Cubical.Foundations.Pointed
import Cubical.Foundations.GroupoidLaws
open import Cubical.Foundations.Equiv
open import Cubical.Foundations.Isomorphism
open import Cubical.Foundations.Univalence using (pathToEquiv)
open import Cubical.Data.Nat using (ℕ; suc; zero; _+_)
open import Cubical.Data.Unit using (tt)
open import Cubical.Data.Sigma using (_×_; ΣPathP)
open import Cubical.Algebra.AbGroup.Base
open import Cubical.HITs.Pushout.Base using (cofib∙; inl; inr; push)
open import Cubical.Homotopy.EilenbergMacLane.Base using (EM∙)
open import Cubical.Homotopy.EilenbergMacLane.Properties using (EM≃ΩEM+1∙)
open import Cubical.Cohomology.EilenbergMacLane.Base using (coHom; coHomRed; coHomFun; coHomFun∙; 0ₕ; 0ₕ∙)
import Cubical.HITs.SetTruncation as ST
import HopfInvariantOne.Geometry.CofiberCounit as C
import HopfInvariantOne.Geometry.ColoredJoinCochain as K
import HopfInvariantOne.Geometry.ColoredJoinCochainSphere as Sphere
open import HopfInvariantOne.Geometry.ColoredJoinAttachingMaps using (into; pair; boundary)
open import HopfInvariantOne.Geometry.ColoredJoinLayerSummands using () renaming (module Disk to DiskFamily)
open import HopfInvariantOne.Geometry.ColoredJoinCells using (Disk)

loop-chart : (G : AbGroup ℓ-zero) (s t : ℕ) → EM∙ G t ≡ K.Loops s (EM∙ G (s + t))
loop-chart G zero t = refl
loop-chart G (suc s) t = loop-chart G s t ∙ cong (K.Loops s) (EM≃ΩEM+1∙ {G = G} (s + t))

module At (s : ℕ) (Z : Pointed₀) where
  bd = into (pair s)
  module Parameter (P : Type₀) where
    e = DiskFamily.enter P bd
    curry : Iso (P → C.ConeData bd Z) (C.ConeData e Z)
    Iso.fun curry φ = (λ { (p , h) → φ p .fst h }) , (λ { (p , b) → φ p .snd b })
    Iso.inv curry h p = (λ d → h .fst (p , d)) , λ b → h .snd (p , b)
    Iso.ret curry _ = refl
    Iso.sec curry _ = refl
    encode : (P → typ (K.Loops s Z)) → cofib∙ e →∙ Z
    encode φ = C.cofiber-extension∙ e (pt Z) (λ z → K.universal s Z (φ (z .fst)) (z .snd))
      (λ z → K.track s Z (φ (z .fst)) (z .snd))
    private
      packets = Sphere.packet-equivalence s Z
      components = codomainIsoDep {A = P} (λ p → equivToIso (_ , packets))
      whole = compIso components (compIso curry (C.cofiberMappingIso e Z))
    equivalence : (P → typ (K.Loops s Z)) ≃ (cofib∙ e →∙ Z)
    equivalence = encode , isoToIsEquiv whole

  module Along {P Q : Type₀} (f : P → Q) where
    module X = Parameter P
    module Y = Parameter Q
    rename : cofib∙ X.e →∙ cofib∙ Y.e
    rename .fst (inl tt) = inl tt
    rename .fst (inr (p , d)) = inr (f p , d)
    rename .fst (push (p , b) i) = push (f p , b) i
    rename .snd = refl
    natural : (g : Q → typ (K.Loops s Z)) → Y.encode g ∘∙ rename ≡ X.encode (λ p → g (f p))
    natural g = ΣPathP (funExt go , sym (Cubical.Foundations.GroupoidLaws.rUnit refl))
      where
      go : (z : typ (cofib∙ X.e)) → Y.encode g .fst (rename .fst z) ≡ X.encode (λ p → g (f p)) .fst z
      go (inl tt) = refl
      go (inr (p , d)) = refl
      go (push (p , b) i) = refl

private
  null-disk : (s : ℕ) (Z : Pointed₀) (x : Disk s) → K.universal s Z (pt (K.Loops s Z)) x ≡ pt Z
  null-disk zero Z tt = refl
  null-disk (suc s) Z (inl x) = refl
  null-disk (suc s) Z (inr tt) = refl
  null-disk (suc s) Z (push x i) j = null-disk s (Ω Z) x j i

  null-track : (s : ℕ) (Z : Pointed₀) (b : boundary (pair s))
    → PathP (λ j → pt Z ≡ null-disk s Z (into (pair s) b) j) (K.track s Z (pt (K.Loops s Z)) b) refl
  null-track zero Z ()
  null-track (suc s) Z (inl x) = refl
  null-track (suc s) Z (inr (inl b)) = refl
  null-track (suc s) Z (inr (inr tt)) = refl
  null-track (suc s) Z (inr (push b i)) j k = null-track s (Ω Z) b j k i
  null-track (suc s) Z (push b i) = refl

zero-cochain : (s : ℕ) (Z : Pointed₀) (P : Type₀)
  → At.Parameter.encode s Z P (λ _ → pt (K.Loops s Z)) ≡ const∙ _ Z
zero-cochain s Z P j .fst (inl tt) = pt Z
zero-cochain s Z P j .fst (inr (p , x)) = null-disk s Z x j
zero-cochain s Z P j .fst (push (p , b) i) = null-track s Z b j i
zero-cochain s Z P j .snd = refl

module Cohomology (P : Type₀) (G : AbGroup ℓ-zero) (s t : ℕ) where
  module A = At s (EM∙ G (s + t))
  module R = A.Parameter P
  scalar : EM∙ G t ≃∙ K.Loops s (EM∙ G (s + t))
  scalar = subst (EM∙ G t ≃∙_) (loop-chart G s t) (idEquiv∙ _)
  representatives : (P → typ (EM∙ G t)) ≃ (cofib∙ R.e →∙ EM∙ G (s + t))
  representatives = compEquiv (isoToEquiv (codomainIsoDep λ (p : P) → equivToIso (scalar .fst))) R.equivalence
  radial : coHom t G P ≃ coHomRed (s + t) G (cofib∙ R.e)
  radial = isoToEquiv (ST.setTruncIso (equivToIso representatives))
  radial-zero : radial .fst (0ₕ t) ≡ 0ₕ∙ (s + t)
  radial-zero = cong ST.∣_∣₂ (cong R.encode (funExt λ _ → scalar .snd) ∙ zero-cochain s (EM∙ G (s + t)) P)

module Natural {P Q : Type₀} (f : P → Q) (G : AbGroup ℓ-zero) (s t : ℕ) where
  module X = Cohomology P G s t
  module Y = Cohomology Q G s t
  module F = X.A.Along f
  pullback : (v : coHom t G Q) → coHomFun∙ (s + t) F.rename (Y.radial .fst v) ≡ X.radial .fst (coHomFun t f v)
  pullback = ST.elim (λ _ → isProp→isSet (ST.squash₂ _ _)) λ g →
    cong ST.∣_∣₂ (F.natural (λ y → Y.scalar .fst .fst (g y)))
