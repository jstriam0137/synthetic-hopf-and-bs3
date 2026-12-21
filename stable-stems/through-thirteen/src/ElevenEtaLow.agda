{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module ElevenEtaLow where

-- A common defining system below the two brackets. Applying the
-- loop projection before adjunction turns the oriented square into
-- degree two without moving the nullhomotopies independently.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.Isomorphism using (Iso)
open import Cubical.Data.Sigma using (_×_)
open import Cubical.HITs.Sn.Base using (S₊∙)
import Cubical.HITs.PropositionalTruncation as T
open import Cubical.HITs.SetTruncation as ST using (∣_∣₂)
open import Cubical.Homotopy.Group.Base using (π'; π'Gr; π'∘∙Hom; 1π')
open import Cubical.Homotopy.Group.SuspensionMap using (suspMap; suspMapπ'Hom; botᵣIso)
open import Cubical.Algebra.Group.Base using (GroupStr)
open import Cubical.Algebra.Group.Morphisms using (IsGroupHom; isInKer)
open import SevenFibreHopf using (module Adj)
open import LowProducts using (η)
open import HigherStems.ScalarComposition using (degree; pinchMultiple-class)
open import FiveCoextensionSquare using (module W)
open import OctonionicInvolution using (a; twice)
open import QuaternionicReadout using (X; Y; w; project)
import QuaternionicReadout as Q
import QuaternionicInvolution
import StemSeven.EtaPre as P
import StemSeven.Signs as Signs
import HigherStems.Toda as Toda
import HigherStems.TodaNaturality as Natural
import TodaAdjunction
import ElevenEtaLift as L
import ElevenEtaMiddle as M
open IsGroupHom

private
  module A = Adj (S₊∙ 3)
  module B = Adj (S₊∙ 6)
  f = Iso.inv (botᵣIso {A = S₊∙ 3} 6) w
  h = η 10
  module U = GroupStr (snd (π'Gr 15 (S₊∙ 4)))
  module V = GroupStr (snd (π'Gr 15 (S₊∙ 7)))
  post = π'∘∙Hom 14 project

abstract
  suspends : isInKer W.E ∣ w ∣₂
  suspends = Signs.At.zero (π'Gr 7 (S₊∙ 5)) (Signs.At.map (π'Gr 7 (S₊∙ 5)) W.E Q.sign)
    W.square-suspends-to-zero

Witness = Σ[ y ∈ π' 16 (S₊∙ 4) ]
  (Toda.Bracket.Member w a (η 11) y ×
    Toda.Bracket.Member (degree 6 2) a (η 11) (fst (Q.At.top 14) y))

private
  module With (i : M.Input) where
    g = fst i
    module C = Toda.Bracket f g h
    module D = TodaAdjunction.On (S₊∙ 3) f g h w a (η 11)
    module F = TodaAdjunction.On (S₊∙ 6) (project ∘∙ f) g h (degree 6 2) a (η 11)
    module Post = Natural.Post project f g h

    abstract
      vanishes : ∣ w ∘∙ suspMap 12 g ∣₂ ≡ 1π' 14
      vanishes = Signs.At.zero (π'Gr 13 (S₊∙ 4))
        (Signs.At.map (π'Gr 13 (S₊∙ 4)) (P.With.At.by g (S₊∙ 4)) Q.sign)
        (cong (fst QuaternionicInvolution.square) (fst (snd i))
          ∙ QuaternionicInvolution.vanishes ∣ a ∣₂ twice)

      defined : T.∥ C.Candidate ∥₁
      defined = C.from-null-classes first (cong ∣_∣₂ (snd (snd i)))
        where
        first : ∣ f ∘∙ g ∣₂ ≡ 1π' 13
        first = sym (Iso.ret (fst (A.adj 12)) ∣ f ∘∙ g ∣₂)
          ∙ cong (fst (A.down 12)) (sym (L.natural (S₊∙ 3) g ∣ f ∣₂)
            ∙ cong (ST.map (_∘∙ suspMap 12 g)) (Iso.sec (fst (A.adj 5)) ∣ w ∣₂)
            ∙ vanishes)
          ∙ pres1 (snd (A.down 12))

      read : (x : π' 15 X) → V.inv (fst (B.up 14) (fst post x)) ≡
        fst (Q.At.top 14) (U.inv (fst (A.up 14) x))
      read x = cong V.inv (cong (λ u → fst (B.up 14) (fst post u)) (sym (Iso.ret (fst (A.adj 14)) x)))
        ∙ sym (presinv (snd (Q.At.top 14)) (fst (A.up 14) x))

    both : C.Candidate → Witness
    both (x , m) = U.inv (fst (A.up 14) x) ,
      D.send (Iso.sec (fst (A.adj 5)) ∣ w ∣₂)
        (cong ∣_∣₂ (P.With.to-normal g) ∙ fst (snd i))
        (cong ∣_∣₂ (P.With.to-normal h)) x m ,
      subst (Toda.Bracket.Member (degree 6 2) a (η 11)) (read x)
        (F.send (Q.degree ∙ pinchMultiple-class 6 2 (idfun∙ _))
          (cong ∣_∣₂ (P.With.to-normal g) ∙ fst (snd i))
          (cong ∣_∣₂ (P.With.to-normal h)) _ (Post.member x m))

abstract
  inhabited : T.∥ Witness ∥₁
  inhabited = T.rec T.squash₁ (λ i → T.map (With.both i) (With.defined i)) M.inhabited
