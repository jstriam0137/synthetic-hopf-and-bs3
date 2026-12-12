{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module HopfInvariantOne.Geometry.StableWordInduction where

-- In the stable range, an additive proposition on a reduced
-- cohomology group can be checked on admissible Steenrod words.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.Equiv using (invEq; secEq)
open import Cubical.Data.Nat using (ℕ; suc; _+_)
open import Cubical.Data.Nat.Order using (_<_)
open import Cubical.Data.Bool using (true; false)
open import Cubical.Algebra.AbGroup.Base
open import Cubical.Algebra.AbGroup.Instances.IntMod using (ℤ/2)
open import Cubical.Algebra.Group.Morphisms using (IsGroupHom; isInIm)
open import Cubical.Homotopy.EilenbergMacLane.Base using (EM∙)
open import Cubical.Cohomology.EilenbergMacLane.Base using (coHomRed; coHomRedGr)
import Cubical.Algebra.DirectSum.DirectSumHIT.Base as DS
import Cubical.HITs.SetTruncation as ST
import Cubical.HITs.PropositionalTruncation as PT
import HopfInvariantOne.Algebra.AdmissibleWords as Words
import HopfInvariantOne.Geometry.StableReducedWordInclusion as Red
import HopfInvariantOne.Geometry.StableSyntheticCohomologyOperations as Stable

module At (k d : ℕ) (small : d < suc k) where
  n = suc k
  K = EM∙ ℤ/2 n
  fundamental : coHomRed n ℤ/2 K
  fundamental = ST.∣ idfun∙ K ∣₂
  H = coHomRedGr (n + d) ℤ/2 K
  private
    module B = Stable.At k d small using (Source; Word; reduced; reduced-word; module S)
    module A = AbGroupStr (H .snd)
    module G = AbGroupStr (B.Source .snd)
    chart = B.reduced .fst
    hom : AbGroupHom B.Source H
    hom = chart .fst , B.reduced .snd

  abstract
    span : (P : H .fst → Type₀) → ((x : H .fst) → isProp (P x))
      → P A.0g → ({x y : H .fst} → P x → P y → P (x A.+ y))
      → ((w : Words.Word) (p : Words.degree w ≡ d) → Words.Admissible w →
          P (Red.At.Data.word K n w fundamental d p))
      → (x : H .fst) → P x
    span P prop z add listed x = subst P (secEq chart x) (all (invEq chart x))
      where
      zero : P (hom .fst G.0g)
      zero = subst P (sym (IsGroupHom.pres1 (hom .snd))) z
      hit : (i : B.Word) (a : _) → P (hom .fst (B.S.B.B.basis i .fst a))
      hit i false = subst (λ u → P (hom .fst u))
        (sym (IsGroupHom.pres1 (B.S.B.B.basis i .snd))) zero
      hit i true = subst P (sym (B.reduced-word i))
        (listed (i .fst) (i .snd .snd) (i .snd .fst))
      all : (v : B.Source .fst) → P (hom .fst v)
      all = DS.DS-Ind-Prop.f _ _ _ _ (λ v → prop (hom .fst v)) zero hit
        (λ {u} {v} a b → subst P (sym (IsGroupHom.pres· (hom .snd) u v)) (add a b))

  -- The inverse image of the image of a homomorphism contains the entire
  -- cohomology group once it contains the admissible words of degree d.
  module IntoImage {S R : AbGroup ℓ-zero}
    (differential : AbGroupHom S R) (pull : AbGroupHom H R) where
    private
      module V = AbGroupStr (snd S)
      module U = AbGroupStr (snd R)
      P : fst H → Type₀
      P x = isInIm differential (fst pull x)

    abstract
      covers : ((w : Words.Word) (p : Words.degree w ≡ d) → Words.Admissible w →
        P (Red.At.Data.word K n w fundamental d p)) → (x : fst H) → P x
      covers = span P (λ _ → PT.squash₁)
        PT.∣ V.0g , IsGroupHom.pres1 (snd differential) ∙ sym (IsGroupHom.pres1 (snd pull)) ∣₁
        (λ {x} {y} → PT.map2 (λ { (v , q) (u , r) → v V.+ u ,
          IsGroupHom.pres· (snd differential) v u ∙ cong₂ U._+_ q r
            ∙ sym (IsGroupHom.pres· (snd pull) x y) }))
