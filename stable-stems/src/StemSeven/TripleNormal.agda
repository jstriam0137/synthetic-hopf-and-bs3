{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module StemSeven.TripleNormal where

-- An integral expression for three times an unstable class in terms
-- of the Whitehead square and the quaternionic projection.
open import Cubical.Foundations.Prelude
open import Cubical.Data.Int.Base using (ℤ; pos)
open import Cubical.Data.Nat.Base using (_·_)
open import Cubical.Data.Fin.Base using (Fin)
open import Cubical.Data.Sigma using (_×_)
import Cubical.HITs.PropositionalTruncation as PT
open import Cubical.Algebra.Group.Base using (Group₀; GroupStr)
open import Cubical.Algebra.Group.Morphisms
open import Cubical.Algebra.Group.ZAction using (_ℤ[_]·_; homPresℤ·)
open import StemThree.TwoPrimaryReadout using (multiply)

module At (A B : Group₀) (E : GroupHom A B) (Q w : fst A)
  (kernel : (x : fst A) → isInKer E x → PT.∥ Σ[ k ∈ ℤ ] k ℤ[ A ]· w ≡ x ∥₁)
  (cover : (v : fst B) → PT.∥ Σ[ i ∈ Fin 8 ] pos 3 ℤ[ B ]· v ≡
    pos (fst i) ℤ[ B ]· (pos 3 ℤ[ B ]· fst E Q) ∥₁) where
  private
    open IsGroupHom
    module G = GroupStr (snd A)
    module H = GroupStr (snd B)
  Decomposition : fst A → Type₀
  Decomposition z = Σ[ k ∈ ℤ ] Σ[ m ∈ ℤ ]
    ((k ℤ[ A ]· w) G.· (m ℤ[ A ]· Q)) ≡ pos 3 ℤ[ A ]· z

  private
    module Case (z : fst A) (i : Fin 8)
      (p : pos 3 ℤ[ B ]· fst E z ≡ pos (fst i) ℤ[ B ]· (pos 3 ℤ[ B ]· fst E Q)) where
      m = pos (fst i · 3)
      u = pos 3 ℤ[ A ]· z
      v = m ℤ[ A ]· Q
      diff = u G.· G.inv v
      agree : fst E u ≡ fst E v
      agree = homPresℤ· E z (pos 3) ∙ p ∙ sym (multiply B (fst E Q) (fst i) 3)
        ∙ sym (homPresℤ· E Q m)
      null : isInKer E diff
      null = pres· (snd E) u (G.inv v) ∙ cong₂ H._·_ agree (presinv (snd E) v) ∙ H.·InvR (fst E v)
      cancel : diff G.· v ≡ u
      cancel = sym (G.·Assoc u (G.inv v) v) ∙ cong (u G.·_) (G.·InvL v) ∙ G.·IdR u
      finish : (Σ[ k ∈ ℤ ] k ℤ[ A ]· w ≡ diff) → Decomposition z
      finish (k , q) = k , m , cong (G._· v) q ∙ cancel
      result : PT.∥ Decomposition z ∥₁
      result = PT.map finish (kernel diff null)
    via : (z : fst A) → (Σ[ i ∈ Fin 8 ] pos 3 ℤ[ B ]· fst E z ≡
      pos (fst i) ℤ[ B ]· (pos 3 ℤ[ B ]· fst E Q)) → PT.∥ Decomposition z ∥₁
    via z (i , p) = Case.result z i p

  abstract
    decompose : (z : fst A) → PT.∥ Decomposition z ∥₁
    decompose z = PT.rec PT.squash₁ (via z) (cover (fst E z))

  module Compare (T : Group₀) (f g : GroupHom A T) (on-w : fst f w ≡ fst g w)
    (on-q : fst f Q ≡ fst g Q) where
    private module K = GroupStr (snd T)
    abstract
      agree : (z : fst A) → fst f (pos 3 ℤ[ A ]· z) ≡ fst g (pos 3 ℤ[ A ]· z)
      agree z = PT.rec (K.is-set _ _) compute (decompose z)
        where
        compute : Decomposition z → fst f (pos 3 ℤ[ A ]· z) ≡ fst g (pos 3 ℤ[ A ]· z)
        compute (k , m , p) = cong (fst f) (sym p)
          ∙ pres· (snd f) a b ∙ cong₂ K._·_
            (homPresℤ· f w k ∙ cong (k ℤ[ T ]·_) on-w ∙ sym (homPresℤ· g w k))
            (homPresℤ· f Q m ∙ cong (m ℤ[ T ]·_) on-q ∙ sym (homPresℤ· g Q m))
          ∙ sym (pres· (snd g) a b) ∙ cong (fst g) p
          where
          a b : fst A
          a = k ℤ[ A ]· w
          b = m ℤ[ A ]· Q
