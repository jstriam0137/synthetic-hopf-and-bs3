{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality #-}
module MarkedRightProduct where

-- Transfer multiplication by a fixed suspended map to a pairing
-- of two spectrum classes. Only the right factor needs a representative.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Equiv using (invEq; secEq)
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.HLevels using (isPropΠ)
open import Cubical.Data.Nat.Base using (ℕ; suc)
open import Cubical.HITs.Sn.Base using (S₊∙)
import Cubical.HITs.SetTruncation as ST
open import Cubical.Algebra.Group.Base using (Group₀)
open import Cubical.Algebra.Group.Morphisms using (GroupHom; GroupEquiv; IsGroupHom)
open import Cubical.Algebra.Group.MorphismProperties using (invGroupEquiv)
open import BinaryTowerLES using (V; module Op)
open import SpectrumPairings using (module Pair)
import StemSeven.EtaPre as Pre
open ST using (∣_∣₂)

open IsGroupHom

module Right (m n : ℕ) (B : Pointed₀) {F G H : Group₀}
  (left : GroupEquiv F (V (suc m) B))
  (right : GroupEquiv G (V n (S₊∙ (suc m))))
  (out : GroupEquiv H (V (suc n) B))
  (y : fst G) (g : S₊∙ (suc n) →∙ S₊∙ (suc m))
  (mark : fst (fst right) y ≡ ∣ g ∣₂) where
  module Pairing = Pair m n B left right (invGroupEquiv out)
  product : GroupHom F H
  product = Pairing.by-right y
  by-map : GroupHom (V (suc m) B) (V (suc n) B)
  by-map = Pre.With.At.by g B

  abstract
    -- Bilinearity sends an involution in either input to one in the output.
    involution : Op.twice G y ≡ Op.1g G →
      (x : fst F) → Op.twice H (fst product x) ≡ Op.1g H
    involution h x = cong (Op.twice H) (Pairing.agrees x y)
      ∙ sym (pres· (snd f) y y) ∙ cong (fst f) h ∙ pres1 (snd f)
      where
      f : GroupHom G H
      f = Pairing.by-left x

    evaluate : (x : fst F) →
      fst (fst out) (fst product x) ≡ fst by-map (fst (fst left) x)
    evaluate x = compare (fst (fst left) x) refl
      where
      compare : (v : fst (V (suc m) B)) → fst (fst left) x ≡ v →
        fst (fst out) (fst product x) ≡ fst by-map v
      compare = ST.elim (λ _ → isProp→isSet (isPropΠ λ _ → ST.squash₂ _ _))
        (λ v p → cong (fst (fst out)) (Pairing.evaluate x y v g p mark) ∙ secEq (fst out) _)

    read-product : (v : fst (V (suc m) B)) →
      fst (fst out) (fst product (invEq (fst left) v)) ≡ fst by-map v
    read-product v = evaluate (invEq (fst left) v) ∙ cong (fst by-map) (secEq (fst left) v)

open import Cubical.Data.Nat.Base using (_+_)
open import StableStems.Range using (module Stem)
open import SpectrumCharts using (G; class; from-base; first)
open import StemSeven.Cyclic120 using (module Chart)
open import Cubical.Algebra.Group.Base using (GroupStr)
open import SpectrumPairings using (read)
open import SuspensionComposition using (raise)
open import ReadSuspensions using (on-class)
import IndexedSuspensions as I

abstract
  first-period : (k : ℕ) (x : fst (G 1 k)) → Op.twice (G 1 k) x ≡ Op.1g (G 1 k)
  first-period k x = cong (x B.·_) (sym (B.·IdR x)) ∙ Chart.period 1 _ (first k) x
    where module B = GroupStr (snd (G 1 k))

  -- Keep both dimensions in the path, avoiding normalization of the suspension tower.
  read-raised : (s k d : ℕ) (g : Stem.Representative s 0) →
    I.Classes.pack (Stem.index s (d + 0)) (suc ((d + 0) + s))
      (fst (fst (read s k (d + 0))) (class s k g)) ≡
    I.Classes.pack (d + Stem.index s 0) (d + suc s)
      ∣ raise (Stem.index s 0) (suc s) d g ∣₂
  read-raised s k d g = I.through s 0 d (invEq (fst (from-base s k)) (class s k g))
    ∙ cong (I.Classes.pack (d + Stem.index s 0) (d + suc s))
      (on-class (Stem.index s 0) (suc s) d (from-base s k) g)
