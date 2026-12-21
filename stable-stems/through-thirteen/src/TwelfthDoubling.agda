{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module TwelfthDoubling where

-- The cokernel of stabilization from S⁷ is killed by two.
-- A desuspension of W₁₃ absorbs one of the two binary obstructions,
-- whether its upper James invariant is zero or nonzero.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Equiv using (invEq; secEq)
open import Cubical.Data.Sum.Base as Sum using (inl; inr)
open import Cubical.Data.Nat using (ℕ)
open import Cubical.Data.Int.Base using (pos)
import Cubical.Data.Empty as Empty
open import Cubical.HITs.Sn.Base using (S₊∙)
import Cubical.HITs.PropositionalTruncation as T
open import Cubical.Homotopy.Group.Base using (π'-comm)
open import Cubical.Algebra.Group.Base using (Group₀; GroupStr)
open import Cubical.Algebra.Group.Morphisms using
  (GroupHom; isInIm; isInKer; isInjective; isSurjective; IsGroupHom)
open import Cubical.Algebra.Group.MorphismProperties using
  (isInjective→isMono; GroupEquiv→GroupHom; compGroupHom)
open import Cubical.Algebra.Group.ZAction using (_ℤ[_]·_; homPresℤ·)
open import StemSeven.TorsionTransfer using (Comm; module Torsion)
open import SphereSections using (from-base)
open import SuspensionComposition using (iterate)
open import WhiteheadReadout using (module Lower; module Upper)
import TwelfthUpper
import TwelfthTen
import TwelfthStabilization as St
import TwelfthSection
import JamesDifferential
open TwelfthUpper.Diagram
open TwelfthUpper.Obstructions
open IsGroupHom

-- If all doubles lie in the image of an injection, their unique
-- preimages form a homomorphism in the opposite direction.
module Transfer {A B : Group₀} (i : GroupHom A B) (inj : isInjective i)
  (comm : Comm B) (liftable : (b : fst B) → isInIm i (pos 2 ℤ[ B ]· b)) where
  private
    module X = GroupStr (snd A)
    module Y = GroupStr (snd B)
    module M = JamesDifferential.Mono i inj
    d = Torsion.scale B comm 2
    v : (b : fst B) → Σ[ a ∈ fst A ] fst i a ≡ fst d b
    v b = M.liftOnce (fst d b) (liftable b)
    r : fst B → fst A
    r b = fst (v b)
    q : (b : fst B) → fst i (r b) ≡ fst d b
    q b = snd (v b)
    mono : {x y : fst A} → fst i x ≡ fst i y → x ≡ y
    mono = isInjective→isMono i inj

  return-map : GroupHom B A
  fst return-map = r
  pres1 (snd return-map) = mono (q _ ∙ pres1 (snd d) ∙ sym (pres1 (snd i)))
  presinv (snd return-map) b = mono (q _ ∙ presinv (snd d) b
    ∙ cong Y.inv (sym (q b)) ∙ sym (presinv (snd i) _))
  pres· (snd return-map) b c = mono (q _ ∙ pres· (snd d) b c
    ∙ cong₂ Y._·_ (sym (q b)) (sym (q c)) ∙ sym (pres· (snd i) _ _))

  abstract
    after : (b : fst B) → fst i (fst return-map b) ≡ pos 2 ℤ[ B ]· b
    after = q
    before : (a : fst A) → fst return-map (fst i a) ≡ pos 2 ℤ[ A ]· a
    before a = mono (q (fst i a) ∙ sym (homPresℤ· i a (pos 2)))

private
  high = iterate 22 10 3
  step = iterate 22 10 2
  full = iterate 21 9 4
  module X = TwelfthTen.Division.Exchange H₁₁ high

  abstract
    adjust : (z : fst A₁₁) → fst step z ≡ W₁₃ → (x : fst A₁₁) → isInIm full (fst high x)
    adjust z q x = Sum.rec (λ p → T.map (λ { (v , h) → v , cong (fst high) h }) (Ten.exact x p))
      (λ p → X.descend E₁₀ Ten.exact x z (read ∙ sym p) killed) (Lower.cases (fst H₁₁ x))
      where
      killed : isInKer high z
      killed = cong (fst E₁₃) q ∙ Thirteen.square-suspends-to-zero
      read : fst H₁₁ z ≡ Lower.one
      read = Sum.rec (λ p → Empty.rec (TwelfthUpper.CriticalSquare.nonzero
        (sym q ∙ T.rec (GroupStr.is-set (snd A₁₃) _ _) (λ { (a , h) →
          T.rec (GroupStr.is-set (snd A₁₃) _ _) (λ { (v , t) →
            let j = iterate 18 6 4
                eq : fst j v ≡ z
                eq = t ∙ h
            in cong (fst step) (sym eq ∙ cong (fst j) (St.injective v
                (cong (fst high) eq ∙ killed)) ∙ pres1 (snd j)) ∙ pres1 (snd step) })
            (St.lift-ten a) }) (Ten.exact z p))))
        (λ h → h) (Lower.cases (fst H₁₁ z))

    twice-ten : (x : fst Stable) → isInIm full (pos 2 ℤ[ Stable ]· x)
    twice-ten x = T.rec T.squash₁ (λ { (v , p) → Sum.rec
      (λ h → T.rec T.squash₁ (λ { (z , u) → T.rec T.squash₁ (λ { (y , q) →
        subst (isInIm full) q (adjust z (cong (fst E₁₂) u ∙ p) y) }) (twice-eleven x) })
        (Eleven.exact v h))
      (λ h → T.rec T.squash₁ (λ { (y , q) → T.map (λ { (a , t) → a , cong (fst high) t
        ∙ homPresℤ· high y (pos 2) ∙ cong (pos 2 ℤ[ Stable ]·_) q }) (Next.twice y) })
        (onto-eleven T.∣ v , p , h ∣₁ x)) (Upper.cases (fst H₁₂ v)) }) (onto-E₁₂ W₁₃)

abstract
  twice : (x : fst Stable) → isInIm St.rise (pos 2 ℤ[ Stable ]· x)
  twice x = St.descend _ (twice-ten x)

module Back = Transfer St.rise St.injective (π'-comm 24 {A = S₊∙ 14}) twice

module At (k : ℕ) where
  open TwelfthSection.At k using (G; from-seven)
  private e = from-base 12 k

  abstract
    doubles : (x : fst G) → isInIm from-seven (pos 2 ℤ[ G ]· x)
    doubles x = T.map (λ { (a , p) → a , cong (fst (fst e)) p
      ∙ homPresℤ· (GroupEquiv→GroupHom e) _ (pos 2) ∙ cong (pos 2 ℤ[ G ]·_) (secEq (fst e) x) })
      (twice (invEq (fst e) x))
