{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module StemSeven.TorsionBridge where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Equiv using (invEq; retEq; secEq)
open import Cubical.Data.Nat using (ℕ)
open import Cubical.Data.Int using (pos)
open import Cubical.HITs.Sn using (S₊∙)
import Cubical.HITs.PropositionalTruncation as T
open import Cubical.Homotopy.Group.Base using (π'-comm)
open import Cubical.Algebra.Group.Base using (GroupStr; Group₀)
open import Cubical.Algebra.Group.Morphisms
open import Cubical.Algebra.Group.MorphismProperties
open import Cubical.Algebra.Group.Subgroup using (kerGroup≡)
open import Cubical.Algebra.Group.ZAction using (_ℤ[_]·_; homPresℤ·)



import StemSeven.TorsionTransfer as TT

module Along (G K : Group₀) (ca : TT.Comm G) (bridge : GroupEquiv G K) where
  module High = TT.Torsion G ca
  private
    module P = GroupStr (snd G)
    module Q = GroupStr (snd K)
    open IsGroupHom

    f : GroupHom G K
    f = GroupEquiv→GroupHom bridge
    g : GroupHom K G
    g = GroupEquiv→GroupHom (invGroupEquiv bridge)

    comm : TT.Comm K
    comm x y = sym (secEq (fst bridge) _) ∙ cong (fst f)
      (pres· (snd g) x y ∙ ca (fst g x) (fst g y)
      ∙ sym (pres· (snd g) y x)) ∙ secEq (fst bridge) _

  module Stable = TT.Torsion K comm

  module At (p : ℕ) where
    private
      module Up = TT.At ca comm f p
      module Down = TT.At comm ca g p
      bij : BijectionIso (High.group p) (Stable.group p)
      BijectionIso.fun bij = Up.restriction
      BijectionIso.inj bij x r = kerGroup≡ (High.scale p)
        (sym (retEq (fst bridge) _) ∙ cong (fst g) (cong fst r) ∙ pres1 (snd g))
      BijectionIso.surj bij y = T.∣ fst Down.restriction y ,
        kerGroup≡ (Stable.scale p) (secEq (fst bridge) (fst y)) ∣₁

    equivalence : GroupEquiv (High.group p) (Stable.group p)
    equivalence = BijectionIsoToGroupEquiv bij

    computes : (v : fst (High.group p)) → fst (fst (fst equivalence) v) ≡ fst f (fst v)
    computes v = refl
