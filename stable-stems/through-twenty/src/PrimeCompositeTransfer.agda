{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module PrimeCompositeTransfer where

-- Transfer a nonzero composite along a span A ← X → B of mod-p
-- cohomology comparisons. The right factor is a suspension, so
-- precomposition acts additively. Only the target degree on A
-- needs an exponent bound.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Data.Nat using (ℕ; _+_)
open import Cubical.Data.Int.Base using (pos)
open import Cubical.Data.Sigma using (_×_)
open import Cubical.HITs.Sn using (S₊∙)
import Cubical.HITs.PropositionalTruncation as T
import Cubical.Data.Empty as Empty
open import Cubical.Relation.Nullary using (¬_)
open import Cubical.Homotopy.Connected
open import Cubical.Homotopy.Group.Base using (1π')
open import Cubical.Algebra.Group.Morphisms using (IsGroupHom; isInKer)
open import Cubical.Algebra.Group.ZAction using (homPresℤ·; rUnitℤ·)
open import StemSeven.EtaPre using (module With)
open import PrimeCofibreTransfer using (Comparison; module On)
open import ThreeByThree using (send; Period)
open import LoopDetection using (Killed)
open IsGroupHom

module Along (p m n : ℕ) (β : S₊∙ (3 + m) →∙ S₊∙ (3 + n))
  {A X B : Pointed₀} (q : X →∙ A) (f : X →∙ B)
  (a : isConnected 3 (typ A)) (b : isConnected 3 (typ B))
  (cq : isConnectedFun 4 (fst q)) (cf : isConnectedFun 4 (fst f))
  (eq : Comparison p (fst q)) (ef : Comparison p (fst f)) where
  private
    module P = With β using (module At; commute)
    module L = On p n q a (cq (pt A)) eq using (X; Y; divide; h)
    module R = On p m f b (cf (pt B)) ef using (Y; divide)
    module Q = On p m q a (cq (pt A)) eq using (Y; h)
    module F = On p n f b (cf (pt B)) ef using (Y; h)

  abstract
    transfer : Killed p Q.Y → (y : fst L.Y) → Period p L.Y y → ¬ isInKer (P.At.by A) y →
      T.∥ Σ[ z ∈ fst F.Y ] Period p F.Y z × (¬ isInKer (P.At.by B) z) ∥₁
    transfer killed y order live = T.map (λ { (v , t , r) → fst F.h v ,
      send {n = p} F.h v t , detect v r }) (L.divide (1π' _) y (order ∙ sym (pres1 (snd L.h))))
      where
      detect : (v : fst L.X) → fst L.h v ≡ y → ¬ isInKer (P.At.by B) (fst F.h v)
      detect v r h = T.rec Empty.isProp⊥ (λ { (w , t , _) → live
        (cong (fst (P.At.by A)) (sym r) ∙ sym (P.commute q v) ∙ cong (fst Q.h) (sym t)
          ∙ homPresℤ· Q.h w (pos p) ∙ killed (fst Q.h w)) })
        (R.divide (fst (P.At.by X) v) (1π' _) (rUnitℤ· R.Y (pos p) ∙ sym (P.commute f v ∙ h)))
