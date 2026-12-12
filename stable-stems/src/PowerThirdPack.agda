{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module PowerThirdPack where

-- Lower a normalized free map by two adjunctions. A pointwise power
-- on the input becomes the corresponding integral multiple in π₆.
open import Cubical.Foundations.Prelude hiding (lift)
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.Function using (_∘_)
open import Cubical.Foundations.Isomorphism using (Iso)
open import Cubical.Data.Nat using (ℕ)
open import Cubical.Data.Nat.Mod using (_mod_)
open import Cubical.Data.Int using (pos; abs)
open import Cubical.Relation.Nullary using (¬_)
open import Cubical.HITs.Sn using (S₊∙)
import Cubical.HITs.SetTruncation as ST
open import Cubical.Homotopy.Loopspace using (Ω)
open import Cubical.Homotopy.Group.Base using (π'Gr)
open import Cubical.Algebra.Group.Morphisms using (GroupEquiv)
open import Cubical.Algebra.Group.MorphismProperties using (GroupEquiv→GroupHom; compGroupEquiv)
open import Cubical.Algebra.Group.ZAction using (_ℤ[_]·_)
open import Cubical.Algebra.Group.Instances.Int using (ℤGroup)
open import Cubical.ZCohomology.GroupStructure using (coHomGr)
open import CrossPower using (power)
import LineAdjunction as L
import LineRead as R
open import PowerThirdUnit
open import PowerThirdScalar
open import PowerThirdRead using (test; detected; H)

Free : Pointed₀ → Type₀
Free X = typ (L.Q 2 X) → typ (Ω Z)

raise : (X : Pointed₀) → ℕ → Free X → Free X
raise X k f = power k ∘ f

pack : (X : Pointed₀) → Free X → X →∙ Target
pack X f = L.pack 2 {A = X} {B = Ω Z} (R.norm (L.Q 2 X) Z f)

Reject : Pointed₀ → Type₀
Reject X = (a : GroupEquiv (coHomGr 6 (typ X)) ℤGroup) (k : ℕ) → ¬ (k mod 3 ≡ 0) →
  ¬ ((f : Free X) →
    abs (fst (fst a) ST.∣ read ∘ fst (pack X (four (raise X k) f)) ∣₂) mod 3 ≡ 0)

private
  S = S₊∙ 6
  E = S₊∙ 8 →∙ Ω Z
  K = π'Gr 7 (Ω Z)
  module A = L.On (Ω Z) 6
  module B = L.On (Ω (Ω Z)) 5
  c = GroupEquiv→GroupHom (compGroupEquiv A.down B.down)
  d : E → S →∙ Target
  d = B.lower ∘ A.lower
  module R₈ = R.Read 7
  cls : E → fst K
  cls = ST.∣_∣₂
  forget : E → Free S
  forget = fst

  abstract
    realize : Σ[ f ∈ E ] d f ≡ bottom
    realize = Iso.fun A.adj (Iso.fun B.adj bottom) ,
      cong B.lower (Iso.ret A.adj (Iso.fun B.adj bottom)) ∙ Iso.ret B.adj bottom

    lift : (k : ℕ) (f : E) → pack S (four (raise S k) (fst f)) ≡ d (four (R₈.mul k) f)
    lift k f = cong (pack S) (sym (commutes forget (R₈.mul k) (raise S k)
      (λ g → funExt (R₈.computed k g)) f)) ∙ cong d (R.normalized (S₊∙ 8) Z (four (R₈.mul k) f))

    linear : (k : ℕ) (f : E) →
      ST.∣ pack S (four (raise S k) (fst f)) ∣₂ ≡ scalar H k ST.∣ d f ∣₂
    linear k f = cong ST.∣_∣₂ (lift k f) ∙ cong (fst c)
      (commutes cls (R₈.mul k) (pos k ℤ[ K ]·_) (R₈.multiple k) f)
      ∙ natural c k ST.∣ f ∣₂

    argued : (f : E) → d f ≡ bottom → Reject S
    argued f p a k u bad = detected a k u
      (cong (λ h → abs (fst (fst a) (test h)) mod 3) (sym
        (linear k f ∙ cong (scalar H k) (cong ST.∣_∣₂ p))) ∙ bad (fst f))

abstract
  sphere : Reject (S₊∙ 6)
  sphere = argued (fst realize) (snd realize)
