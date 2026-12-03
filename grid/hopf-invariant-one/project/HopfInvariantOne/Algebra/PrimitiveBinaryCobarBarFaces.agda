{-# OPTIONS --safe --cubical #-}
module HopfInvariantOne.Algebra.PrimitiveBinaryCobarBarFaces where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Equiv
open import Cubical.Foundations.Isomorphism using (iso; isoToEquiv)
open import Cubical.Data.Nat.Base using (ℕ; zero; suc)
open import Cubical.Data.Bool.Base using (Bool; false; true)
open import Cubical.Data.Maybe.Base using (Maybe; nothing; just)
open import Cubical.Data.Unit.Base using (tt)
import Cubical.Data.Vec.Base as Vec
import Cubical.Data.FinData.Base as Fin
open import Cubical.Algebra.AbGroup.Base
open import Cubical.Algebra.AbGroup.Instances.Pi using (ΠAbGroup)
open import Cubical.Algebra.Group.MorphismProperties using (makeIsGroupHom; compGroupEquiv)
import HopfInvariantOne.Algebra.AugmentedTensorContraction as AC
import HopfInvariantOne.Algebra.PrimitiveBinaryCobarTable as Table
import HopfInvariantOne.Algebra.ColoredCobarReducedCoupling as Coupling
import HopfInvariantOne.Algebra.ExteriorBarDual as Dual
import HopfInvariantOne.Algebra.FiniteDirectSumCoordinates as Coordinates
import HopfInvariantOne.Algebra.ExteriorFiniteIndices as Indices
import HopfInvariantOne.Algebra.CosimplicialDifferential as FinSum

-- Relate the actual finite-color comparison target to the checked
-- exterior bar complex by its coefficient evaluation in every degree.
module At (n : ℕ) where
  module T = Table.At n
  module F = T.F
  module B = Dual.Construction n
  open AbGroupStr (AC.Scalars .snd) using (0g; _+_; +IdR)
  twice : ∀ x → x + x ≡ 0g
  twice false = refl
  twice true = refl
  module Q = Coupling.At T.A T.table AC.Scalars twice
  module S = FinSum.Summation AC.Scalars
  Word = F.N.Word

  pack : ∀ {r} → Vec.Vec T.A r → Word r
  pack Vec.[] = tt
  pack (a Vec.∷ as) = a , pack as
  unpack : ∀ r → Word r → Vec.Vec T.A r
  unpack zero tt = Vec.[]
  unpack (suc r) (a , as) = a Vec.∷ unpack r as
  pack-unpack : ∀ r w → pack (unpack r w) ≡ w
  pack-unpack zero tt = refl
  pack-unpack (suc r) (a , as) = cong (a ,_) (pack-unpack r as)
  unpack-pack : ∀ {r} (as : Vec.Vec T.A r) → unpack r (pack as) ≡ as
  unpack-pack Vec.[] = refl
  unpack-pack (a Vec.∷ as) = cong (a Vec.∷_) (unpack-pack as)

  module Level (r : ℕ) where
    module K = Coordinates.Canonical (Word r) (Indices.Construction.normal-discrete n r) AC.Scalars
    Vector = ΠAbGroup {X = Vec.Vec T.A r} (λ _ → AC.Scalars)
    reindex : AbGroupEquiv K.Coordinates Vector
    reindex .fst = isoToEquiv (iso (λ f v → f (pack v)) (λ g w → g (unpack r w))
      (λ g → funExt (λ v → cong g (unpack-pack v))) (λ f → funExt (λ w → cong f (pack-unpack r w))))
    reindex .snd = makeIsGroupHom (λ f g → refl)
    coordinates : AbGroupEquiv (B.At.Group r) Vector
    coordinates = compGroupEquiv (K.equivalence (Indices.Construction.normal-finite n r)) reindex

  private
    eval : ∀ {r} → (Word r → Bool) → Maybe (Word r) → Bool
    eval f nothing = false
    eval f (just w) = f w
    head-coordinate : ∀ {r} (f : Word (suc r) → Bool) (p : Maybe T.A) (as : Vec.Vec T.A r)
      → Q.sum (λ z → f (z , pack as)) (Table.entries p) ≡ eval f (F.attach r p (pack as))
    head-coordinate f nothing as = refl
    head-coordinate f (just a) as = +IdR _
    prefix-coordinate : ∀ r (f : Word (suc r) → Bool) a p → eval (λ w → f (a , w)) p ≡ eval f (F.prefix r a p)
    prefix-coordinate r f a nothing = refl
    prefix-coordinate r f a (just w) = refl

    face-sum : ∀ r (f : Word r → Bool) (as : Vec.Vec T.A (suc r))
      → Q.n-step (λ w → f (pack w)) as ≡ S.sumFin (suc r) (λ i → eval f (F.tailFace r i (pack as)))
    face-sum zero f (a Vec.∷ Vec.[]) = refl
    face-sum (suc r) f (a Vec.∷ b Vec.∷ as) = cong₂ _+_ (head-coordinate f (F.combine a b) as)
      (face-sum r (λ w → f (a , w)) (b Vec.∷ as) ∙ S.sum-cong (suc r) _ _
        (λ i → prefix-coordinate r f a (F.tailFace r i (b , pack as))))
    evaluate : ∀ r x p → eval (λ w → B.At.coefficient r w x) p ≡ B.maybeCoefficient r p x
    evaluate r x nothing = refl
    evaluate r x (just w) = refl

  differential : ∀ r (x : B.At.Group r .fst)
    → Q.n-step (Level.coordinates r .fst .fst x) ≡ Level.coordinates (suc r) .fst .fst (B.d r .fst x)
  differential r x = funExt λ as → face-sum r (λ w → B.At.coefficient r w x) as
    ∙ S.sum-cong (suc r) _ _ (λ i → evaluate r x (F.tailFace r i (pack as))) ∙ sym (B.d-coefficient r (pack as) x)
