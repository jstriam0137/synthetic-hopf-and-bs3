{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module TernaryRelativeSpan where

-- A cyclic exponent-three obstruction group and a kernel of
-- triples give a cyclic quotient modulo three. Any class outside
-- the triples generates it. Only doubles need lift.
open import Cubical.Foundations.Prelude
open import Cubical.Data.Nat.Base using (ℕ; suc; _·_)
open import Cubical.Data.Int.Base using (pos)
open import Cubical.Data.Int.Properties using (pos+)
open import Cubical.Relation.Nullary using (¬_)
import Cubical.Data.Empty as Empty
import Cubical.HITs.PropositionalTruncation as T
open import Cubical.Algebra.Group.Base using (Group₀; GroupStr)
open import Cubical.Algebra.Group.Morphisms
open import Cubical.Algebra.Group.ZAction using (_ℤ[_]·_; homPresℤ·; distrℤ·)
open import StemSeven.TorsionTransfer using (Comm; inverse)
open import StemThree.TwoPrimaryReadout using (multiply)
open import ThreeByThree using (Period)
import ScalarDivision
open IsGroupHom

module Cyclic (K : Group₀) where
  private module B = GroupStr (snd K)
  Spans : fst K → Type₀
  Spans t = (w : fst K) → T.∥ Σ[ n ∈ ℕ ] pos n ℤ[ K ]· t ≡ w ∥₁

  module At (t : fst K) (p : Period 3 K t) (u : fst K) (nz : ¬ (u ≡ B.1g)) where
    private
      abstract
        back : (n : ℕ) → pos n ℤ[ K ]· t ≡ u → Σ[ k ∈ ℕ ] pos k ℤ[ K ]· u ≡ t
        back 0 q = Empty.rec (nz (sym q))
        back 1 q = 1 , B.·IdR u ∙ sym q ∙ B.·IdR t
        back 2 q = 2 , cong (pos 2 ℤ[ K ]·_) (sym q) ∙ snd (inverse 3 2 2 1 refl) K t p
        back (suc (suc (suc n))) q = back n (sym (B.·IdL _)
          ∙ cong (B._· (pos n ℤ[ K ]· t)) (sym p) ∙ sym (distrℤ· K t (pos 3) (pos n))
          ∙ cong (_ℤ[ K ]· t) (sym (pos+ 3 n)) ∙ q)

    abstract
      change : Spans t → Spans u
      change s w = T.map2 (λ { (n , a) (m , b) →
        let k , r = back n a
        in m · k , multiply K u m k ∙ cong (pos m ℤ[ K ]·_) r ∙ b }) (s u) (s w)

module At {G H K : Group₀} (c : Comm G) (f : GroupHom H G) (d : GroupHom H K)
    (dbl : (x : fst G) → isInIm f (pos 2 ℤ[ G ]· x))
    (ker : (z : fst H) → isInKer d z → ScalarDivision.At.Has G c 3 (fst f z))
    (period : (v : fst K) → Period 3 K v)
    (cyclic : T.∥ Σ[ v ∈ fst K ] Cyclic.Spans K v ∥₁)
    (u : fst G) (miss : ¬ (ScalarDivision.At.Has G c 3 u)) where
  module A = GroupStr (snd G)
  module B = GroupStr (snd K)
  module L = GroupStr (snd H)
  module D = ScalarDivision.At G c 3
  open Cyclic K
  private
    double = D.times 2
    twice = ScalarDivision.At.P G c 2

    module Above (v : fst H) (e : fst f v ≡ double u) where
      abstract
        live : ¬ (fst d v ≡ B.1g)
        live k = miss (D.drop 2 2 1 refl u (subst D.Has e (ker v k)))

        full : Spans (fst d v)
        full x = T.rec T.squash₁ (λ { (t , s) → Cyclic.At.change K t (period t) _ live s x }) cyclic

        compare : (x : fst G) (w : fst H) (r : fst f w ≡ double x) (n : ℕ)
          → pos n ℤ[ K ]· (fst d v) ≡ fst d w → D.Has (x A.· A.inv (pos n ℤ[ G ]· u))
        compare x w r n q = D.drop 2 2 1 refl _ (subst D.Has
          (pres· (snd f) w _ ∙ cong₂ A._·_ r (presinv (snd f) _
            ∙ cong A.inv (homPresℤ· f v (pos n) ∙ cong (D.times n) e
              ∙ sym (homPresℤ· twice u (pos n))) ∙ sym (presinv (snd twice) _))
            ∙ sym (pres· (snd twice) x _))
          (ker (w L.· L.inv (pos n ℤ[ H ]· v)) (pres· (snd d) w _
            ∙ cong (fst d w B.·_) (presinv (snd d) _ ∙ cong B.inv (homPresℤ· d v (pos n) ∙ q))
            ∙ B.·InvR _)))

  abstract
    span : (x : fst G) → T.∥ Σ[ n ∈ ℕ ] D.Has (x A.· A.inv (pos n ℤ[ G ]· u)) ∥₁
    span x = T.rec2 T.squash₁ (λ { (v , e) (w , r) → T.map
      (λ { (n , q) → n , Above.compare v e x w r n q }) (Above.full v e (fst d w)) }) (dbl u) (dbl x)
