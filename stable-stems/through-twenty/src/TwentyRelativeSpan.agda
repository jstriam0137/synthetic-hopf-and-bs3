{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module TwentyRelativeSpan where

-- The two indicated tests on the base, together with the four-stage
-- observations, suffice to compare all degree-63 readings.

open import Cubical.Foundations.Prelude

private module TwentyRelativeComparison where
  -- The corrected evaluation and the usual one have the same
  -- formal words in degree 64. The preceding row correspondence
  -- uses only the first six letters of the fourth layer.
  open import Cubical.Data.Bool using (Bool; false; true; _and_; if_then_else_)
  open import Cubical.Data.Nat using (_≡ᵇ_)
  open import Cubical.Data.List using (_∷_; _++_)
  open import SteenrodChains
  open import SteenrodBasisCoverage
  open import StableProfiles using (P3; P4; R4)
  open import TwentyRelativeDomain using (P; Q; R)
  import TwentyRelativeCertificate as C

  module At (l : Bool) where
    open C.Fixed l using (row; section)

    inverse : Key → Bool
    inverse t = all (basis P3 21) (column row t) and isEmpty (parity (t ∷ apply section (column row t)))

    image : Key → Bool
    image t = good Q 21 t and (all (good P 21) (column R t) and
      isEmpty (parity (column R4 t ++ apply (column row) (column R t))))

  private
    at : Profile → (Key → Bool) → Key → Bool
    at p f t = if weight p t ≡ᵇ 21 then f t else true

    recover : (l : Bool) → check P 21 (at P (At.inverse l)) ≡ true
    recover false = refl
    recover true = refl

    compatible : (l : Bool) → check P4 21 (at P4 (At.image l)) ≡ true
    compatible false = refl
    compatible true = refl

    verify : (p : Profile) (f : Key → Bool) → check p 21 (at p f) ≡ true →
      (t : Key) → Basic p 21 t → True (f t)
    verify p f e t b = subst (λ u → True (if u ≡ᵇ 21 then f t else true))
      (snd (fst b)) (covers p 21 (at p f) (holds e) 21 (0 , refl) t b)

  abstract
    injective : (l : Bool) (t : Key) → Basic P 21 t → True (At.inverse l t)
    injective l = verify P (At.inverse l) (recover l)

    transportable : (l : Bool) (t : Key) → Basic P4 21 t → True (At.image l t)
    transportable l = verify P4 (At.image l) (compatible l)

open import Cubical.Foundations.Pointed
open import Cubical.Data.Bool using (Bool)
open import Cubical.Data.Nat.Order using (≤-trans; ≤-+ˡ)
import Cubical.HITs.PropositionalTruncation as T
open import Cubical.Algebra.AbGroup.Base
open import Cubical.Algebra.Group.Morphisms using (IsGroupHom; isInIm; isInKer)
open import Cubical.Algebra.Group.MorphismProperties using (compGroupHom)
open import Cubical.Cohomology.EilenbergMacLane.Base using (coHomHom∙)
open import AdamsStage using (Spots; module State)
open import AdamsTerms using (H; module At)
open import AdamsContraction using (module Maps)
open import FreeSteenrodLayer using (module Layer)
open import StableProfiles using (P2; P3; R3; P4; R4)
open import TwentyRelativeDomain
open import TwentyRelativeEvaluation using (module L; module J; module With; module Pull)
open import TwentyRelativeCertificate using (module Fixed)
private module Compare = TwentyRelativeComparison using (injective; transportable)
import TwentyRelativeRestriction as Restrict
import TwentyRelativeStage as Stage
import ColumnTransport
import BinarySubspace as Sub
open IsGroupHom

module Old = Layer P4 41 using (module AtDegree; L; strand)
module M = Stage.M
private
  module Basis = J.AtDegree.InRange 21 (20 , refl) using (extend)
  module Basis' = L.AtDegree.InRange 21 (20 , refl) using (generate)
  module Basis₄ = Old.AtDegree.InRange 21 (19 , refl) using (generate)
  -- The old fourth layer maps 63-dimensional words to degree 64.
  -- All those words are also present in M.

module Over (l : Bool) (X : Pointed₀) (o : Spots P3 42 X)
  (ready : State.Ready P3 42 X o 32)
  (presented : State.From.Presented P3 42 X o P2 R3 32) where
  module Stage₄ = Stage.At l X o ready presented using (Realization; comparison)
  module A = Restrict.Over l X o ready presented using (module End; integral; end; module Origin)
  module C = On l X o using (B; next; j)
  private
    module U = With l using (module Sub; ψ)
    module S = Fixed l
    module Cross = ColumnTransport.At (L.strand 21) (J.strand 21) S.row (U.Sub.map 21) (Pull.realizes l 21)
      using (module From; module Mono)
  module Kernel = Cross.Mono S.section (Compare.injective l) Basis'.generate Basis.extend
    using (injective)
  private
    module Bound = Stage.At.W.R l X o ready presented 63 (≤-trans (≤-+ˡ {k = 1} (≤-+ˡ {k = 42} (1 , refl))) (19 , refl))
      using (module D; module High; boundary; kernel; δ)

  module Given (g : AbGroupHom (H Old.L 63) (H J.L 64))
    (law : Maps.Realizes (Old.strand 21) (J.strand 21) R4 g)
    (exact : (x : fst (H J.L 64)) → isInKer (A.Origin.read 21) x → isInIm g x)
    (v : Stage₄.Realization) where
    module O = Stage.At.Given.O l X o ready presented v using (read)
    module Law = Stage.At.Given.Law l X o ready presented v using (realizes)
    module Action = Stage.At.Given.Action l X o ready presented v using (map)
    module Transfer = Cross.From (M.strand 21) (Old.strand 21) R R4 (Action.map 21 (1 , refl)) g
      (Law.realizes 21 (1 , refl)) law (Compare.transportable l) Kernel.injective Basis₄.generate
      using (descend)

    abstract
      cover : (x : fst (H C.next 63)) → isInIm (compGroupHom (O.read 21) Bound.δ) (fst Bound.δ x)
      cover x = Transfer.descend y (exact _ e)
        where
        y : fst (H L.L 64)
        y = fst Bound.δ x
        e : isInKer (A.Origin.read 21) (fst (U.Sub.map 21) y)
        e = sym (Stage₄.comparison 21 y)
          ∙ cong (fst i) (Bound.kernel x) ∙ pres1 (snd i)
          where
          i : AbGroupHom (H C.B 64) (H X 64)
          i = coHomHom∙ 64 C.j

      span : (E : Sub.Subspace (H C.next 63)) →
        Sub.has E A.End.point → Sub.has E A.integral →
        ((x : fst (H M.L 63)) → Sub.has E (fst (O.read 21) x)) →
        (x : fst (H C.next 63)) → Sub.has E x
      span E a b check = Sub.Via.all E Bound.δ (O.read 21) (At.red-two C.next 63) ker check cover
        where
        ker : (x : fst (H C.next 63)) → isInKer Bound.δ x → Sub.has E x
        ker x e = T.rec (Sub.prop E x) (λ { (v , t) → subst (Sub.has E) t (A.end E a b v) })
          (Bound.D.kernel-connecting-image-restriction x (sym (Bound.boundary x)
            ∙ cong Bound.High.pull e ∙ pres1 (snd Bound.High.iso)))
