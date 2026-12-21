{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module TwelfthSection where

-- The obstruction and the two-primary bound in every section retaining
-- degree 12. In particular any class of two-power order which already
-- comes from S⁹ vanishes, independently of the Whitehead calculation.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Equiv using (invEq; secEq; retEq)
open import Cubical.Foundations.HLevels using (isOfHLevelRespectEquiv)
open import Cubical.Foundations.Univalence using (hPropExt)
open import Cubical.Data.Nat using (ℕ; _+_; _^_)
open import Cubical.Data.Int.Base using (pos)
open import Cubical.Data.Sigma using (_×_)
import Cubical.HITs.PropositionalTruncation as T
open import Cubical.Algebra.Group.Base using (GroupStr; Group₀)
open import Cubical.Algebra.Group.Morphisms using
  (GroupHom; GroupEquiv; IsGroupHom; isInIm; isInjective; isSurjective)
open import Cubical.Algebra.Group.MorphismProperties using
  (compGroupHom; compGroupEquiv; compSurjective; GroupEquiv→GroupHom;
   invGroupEquiv; isPropIsSurjective)
open import Cubical.Algebra.Group.ZAction using (_ℤ[_]·_; homPresℤ·)
open import SphereSections using (πˢ; sphere≤; from-base)
open import SuspensionComposition using (iterate)
open import ThreeByThree using (Period)
import TwelfthLower
import TwelfthUpper
import TwelfthStem
open TwelfthLower.Middle using (A₇; double)
open TwelfthUpper.Diagram using (A₉; Stable)
open TwelfthStem.Bounds using (Nonzero)
open import TwelfthAtSeven using (on-seven)
import TwelfthStabilization as B
module O = TwelfthStem.Obstruction
open IsGroupHom using (pres1)

module At (k : ℕ) where
  G = πˢ 12 (sphere≤ (k + 12))
  private
    module X = GroupStr (snd G)
    e = from-base 12 k
    f = GroupEquiv→GroupHom e
    g = GroupEquiv→GroupHom (invGroupEquiv e)

    abstract
      reflects : (x : fst Stable) → fst f x ≡ X.1g → x ≡ GroupStr.1g (snd Stable)
      reflects x q = sym (retEq (fst e) x) ∙ cong (fst g) q ∙ pres1 (snd g)

  from-seven : GroupHom A₇ G
  from-seven = compGroupHom B.rise f

  from-nine : GroupHom A₉ G
  from-nine = compGroupHom (iterate 20 8 5) f

  abstract
    injective : isInjective from-seven
    injective x q = B.injective x (reflects (fst B.rise x) q)

    obstruction : isSurjective from-seven ≡ Nonzero
    obstruction = hPropExt (isPropIsSurjective from-seven) (isPropIsSurjective B.rise)
      (λ h x → T.map (λ { (v , q) → v , sym (retEq (fst e) (fst B.rise v))
        ∙ cong (fst g) q ∙ retEq (fst e) x }) (h (fst f x)))
      (λ h → compSurjective B.rise f h (λ x → T.∣ fst g x , secEq (fst e) x ∣₁))
      ∙ O.criterion

    vanishing : isContr (fst G) ≡ (isContr (fst A₇) × Nonzero)
    vanishing = hPropExt isPropIsContr isPropIsContr
      (isOfHLevelRespectEquiv 0 (fst (invGroupEquiv e)))
      (isOfHLevelRespectEquiv 0 (fst e)) ∙ TwelfthStem.criterion

    killed : (r : ℕ) (x : fst G) → Period (2 ^ r) G x → isInIm from-nine x → x ≡ X.1g
    killed r x p = T.rec (X.is-set _ _) λ { (v , q) →
      low (invEq (fst double) v) (cong (fst from-nine) (secEq (fst double) v) ∙ q) }
      where
      low : (a : fst A₇) → fst from-seven a ≡ x → x ≡ X.1g
      low a t = sym t ∙ cong (fst from-seven) (on-seven r a (injective _
        (homPresℤ· from-seven a (pos (2 ^ r)) ∙ cong (pos (2 ^ r) ℤ[ G ]·_) t ∙ p)))
        ∙ pres1 (snd from-seven)

  equivalence : Nonzero → GroupEquiv A₇ G
  equivalence nz = compGroupEquiv (B.With.equivalence nz) e
