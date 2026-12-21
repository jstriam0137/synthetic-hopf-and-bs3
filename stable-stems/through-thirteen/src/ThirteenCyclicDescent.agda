{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module ThirteenCyclicDescent where

-- After multiplication by powers of two, double suspension covers
-- π₁₈(S⁵) modulo one cyclic subgroup. The same choice works on
-- every quotient, in particular on any subsequent surjective suspension.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.Isomorphism using (Iso)
open import Cubical.Data.Int.Base using (ℤ; pos)
import Cubical.HITs.PropositionalTruncation as T
import Cubical.HITs.SetTruncation as ST
open import Cubical.Homotopy.Group.Base using (π'; π'Gr; π'∘∙Hom)
open import Cubical.Algebra.Group.Base using (Group₀; GroupStr)
open import Cubical.Algebra.Group.Morphisms using (IsGroupHom; GroupHom; isInIm; isSurjective)
open import Cubical.Algebra.Group.MorphismProperties using (GroupIso→GroupHom; compGroupHom; idGroupHom)
open import Cubical.Algebra.Group.ZAction using (_ℤ[_]·_; homPresℤ·)
open import StemSeven.JamesReading using (module M; identity; stage)
open import FiveSuspensionReflection using (module Degree)
open Degree 16 using (G; E₄; E₅)
open import AlphaBetaRise using (module Four)
open import AlphaBetaDescent using (double; triple; descends)
open import RimDirection using (J₂; i; Spans; scale; direction)
import ThirteenFiniteJames as Fin
open IsGroupHom

stretch : (B : Group₀) → fst B → fst B
stretch B x = pos 8 ℤ[ B ]· (pos 2 ℤ[ B ]· (pos 16 ℤ[ B ]· x))

Cyclic : {B : Group₀} → GroupHom Four.D₃ B → fst B → Type₀
Cyclic {B} E c = (x : fst B) → T.∥ Σ[ k ∈ ℤ ] isInIm E
  (pos 8 ℤ[ B ]· (stretch B (pos 4 ℤ[ B ]· x) Y.· Y.inv (k ℤ[ B ]· c))) ∥₁
  where module Y = GroupStr (snd B)

module Transfer where
  module V = M.InDegree 16
  module U = GroupStr (snd J₂)
  a = π'∘∙Hom 16 identity

  abstract
    agrees : (u : π' 17 stage) → fst V.realize (fst a u) ≡ Iso.fun (fst V.adj) (fst Fin.read u)
    agrees = ST.elim (λ _ → ST.isSetPathImplicit) λ g →
      cong (Iso.fun (fst V.adj)) (cong ST.∣_∣₂ (sym (∘∙-assoc M.read identity g)))

    four : (x : fst G) → isInIm V.realize (pos 4 ℤ[ G ]· x)
    four x = T.map (λ { (u , t) → fst a u , agrees u ∙ cong (Iso.fun (fst V.adj)) t
      ∙ homPresℤ· (GroupIso→GroupHom V.adj) (Iso.inv (fst V.adj) x) (pos 4)
      ∙ cong (pos 4 ℤ[ G ]·_) (Iso.sec (fst V.adj) x) }) (Fin.four (Iso.inv (fst V.adj) x))

  module Along {B : Group₀} (f : GroupHom G B) (onto : isSurjective f) where
    module Y = GroupStr (snd B)
    r = compGroupHom V.realize f
    E = compGroupHom double f

    abstract
      lifted : (x : fst B) → isInIm r (pos 4 ℤ[ B ]· x)
      lifted x = T.rec T.squash₁ (λ { (y , p) → T.map (λ { (z , t) → z ,
        cong (fst f) t ∙ homPresℤ· f y (pos 4) ∙ cong (pos 4 ℤ[ B ]·_) p }) (four y) }) (onto x)

      low : (u : fst Four.A) → isInIm E (pos 8 ℤ[ B ]· fst r (fst i u))
      low u = T.∣ fst (descends u) , cong (fst f) (snd (descends u)
        ∙ cong (pos 8 ℤ[ G ]·_) (sym (V.realize-bottom u)))
        ∙ homPresℤ· f (fst V.realize (fst i u)) (pos 8) ∣₁

      read : (u : fst J₂) → fst r (scale u) ≡ stretch B (fst r u)
      read u = homPresℤ· r (pos 2 ℤ[ J₂ ]· (pos 16 ℤ[ J₂ ]· u)) (pos 8)
        ∙ cong (pos 8 ℤ[ B ]·_) (homPresℤ· r (pos 16 ℤ[ J₂ ]· u) (pos 2)
          ∙ cong (pos 2 ℤ[ B ]·_) (homPresℤ· r u (pos 16)))

      spans : (c : fst J₂) → Spans c → Cyclic E (fst r c)
      spans c span x = T.rec T.squash₁ (λ { (z , t) → T.map (λ { (k , hit) → k ,
        T.rec T.squash₁ (λ { (u , p) → subst (λ y → isInIm E (pos 8 ℤ[ B ]· y))
          (cong (fst r) p ∙ pres· (snd r) (scale z) (U.inv (k ℤ[ J₂ ]· c))
            ∙ cong₂ Y._·_ (read z ∙ cong (stretch B) t)
              (presinv (snd r) (k ℤ[ J₂ ]· c) ∙ cong Y.inv (homPresℤ· r c k)))
          (low u) }) hit }) (span z) }) (lifted x)

open Transfer

abstract
  quotient : {B : Group₀} (f : GroupHom G B) → isSurjective f →
    T.∥ Σ[ c ∈ fst B ] Cyclic (compGroupHom double f) c ∥₁
  quotient f onto = T.map (λ { (c , s) → fst f (fst V.realize c) , Along.spans f onto c s }) direction

  cyclic : T.∥ Σ[ c ∈ fst G ] Cyclic double c ∥₁
  cyclic = T.map (λ { (c , s) → fst V.realize c , Along.spans idGroupHom (λ x → T.∣ x , refl ∣₁) c s }) direction
