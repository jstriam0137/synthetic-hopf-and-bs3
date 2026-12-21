{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module MooreMiddleLift where

-- A point over 120σ suffices even if it has nonzero top projection.
-- Read the difference from this point in the cyclic kernel. Changing
-- the normalized Moore lift by iε changes that reading by two.
open import Cubical.Foundations.Prelude
open import Cubical.Data.Unit using (tt)
open import Cubical.Data.Fin.Base using (fzero≠fone)
open import Cubical.Data.Nat.Base using (suc)
open import Cubical.Data.Int.Base using (pos)
open import Cubical.Relation.Nullary using (¬_)
open import Cubical.Algebra.Group.Base using (GroupStr)
open import Cubical.Algebra.Group.Subgroup using (kerGroup≡)
open import Cubical.Algebra.Group.Morphisms using (IsGroupHom; isInKer)
open import Cubical.Algebra.Group.MorphismProperties using (invGroupEquiv)
open import Cubical.Algebra.Group.ZAction using (_ℤ[_]·_; homPresℤ·; rUnitℤ·)
open import StemEight using (module Cone)
open import MuClassification using (C₂)
open import MooreEta using (G; H; mark)
open import MooreDetector using (iε)
open import MooreEtaCell using (Target; forget)
open import MooreEtaCellDouble using (root; shift; twice)
open import MooreEtaCellDetection using (C₄)
open import MooreMiddleCell using (middle; vanishes; extends)
open import MooreMiddleChart using (Fibre; chart; read; two)
import MooreNormalized as N
import NineDetector as ND
open IsGroupHom

private
  module A = GroupStr (snd Target)
  module B = GroupStr (snd G)
  module X = GroupStr (snd H)
  module F = GroupStr (snd Fibre)
  module U = GroupStr (snd C₄)

  high : fst C₄ → fst C₂
  high (0 , _) = 0 , tt
  high (1 , _) = 0 , tt
  high (2 , _) = 1 , tt
  high (3 , _) = 1 , tt
  high (suc (suc (suc (suc _))) , ())

  flip : (x : fst C₄) → ¬ (high x ≡ high (x U.· (2 , tt)))
  flip (0 , _) = fzero≠fone
  flip (1 , _) = fzero≠fone
  flip (2 , _) p = fzero≠fone (sym p)
  flip (3 , _) p = fzero≠fone (sym p)
  flip (suc (suc (suc (suc _))) , ())

  erased : isInKer middle shift
  erased = cong (fst middle) (sym twice) ∙ homPresℤ· middle root (pos 2)
    ∙ cong (pos 2 ℤ[ G ]·_) (vanishes Cone.Vν) ∙ rUnitℤ· G (pos 2)

module At (z : fst Target) (p : fst middle z ≡ mark) where
  difference : N.Normalized → fst Fibre
  difference x = A.inv z A.· fst forget (N.value x) ,
    pres· (snd middle) (A.inv z) (fst forget (N.value x))
      ∙ cong₂ B._·_ (presinv (snd middle) z)
        (extends (N.value x) ∙ snd (fst x) ∙ sym p)
      ∙ B.·InvL (fst middle z)

  coordinate : N.Normalized → fst C₄
  coordinate x = read (difference x)

  tag : N.Normalized → fst C₂
  tag x = high (coordinate x)

  abstract
    translate : (x y : N.Normalized) → N.value y ≡ N.value x X.· iε →
      difference y ≡ difference x F.· (shift , erased)
    translate x y h = kerGroup≡ middle
      (cong (A.inv z A.·_) (cong (fst forget) h ∙ pres· (snd forget) (N.value x) iε)
        ∙ A.·Assoc (A.inv z) (fst forget (N.value x)) shift)

    change : (x y : N.Normalized) → N.value y ≡ N.value x X.· iε →
      coordinate y ≡ coordinate x U.· (2 , tt)
    change x y h = cong read (translate x y h)
      ∙ pres· (snd (invGroupEquiv chart)) (difference x) (shift , erased)
      ∙ cong (coordinate x U.·_) (two erased)

    separates : N.Separates tag
    separates x y h e = flip (coordinate x) (e ∙ cong high (change x y h))

  complement : ND.Choice
  complement = N.Select.complement tag separates
