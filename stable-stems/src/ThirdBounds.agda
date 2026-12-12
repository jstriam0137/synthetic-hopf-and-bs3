{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module ThirdBounds where

-- Two presentations of the fourth stem and a generation lemma for
-- the order-three subgroup, independent of the choice of its sign.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Function using (_∘_)
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.Pointed.Homogeneous
open import Cubical.Foundations.GroupoidLaws using (rUnit; rCancel; lCancel; assoc)
open import Cubical.Foundations.Isomorphism using (Iso; idIso; isoToEquiv)
open import Cubical.Foundations.Equiv using (invEq; secEq; retEq)
open import Cubical.Data.Nat using (ℕ; suc)
open import Cubical.Data.Int.Base using (pos)
open import Cubical.Relation.Nullary using (¬_; Dec; yes; no)
open import Cubical.Data.Fin.Base using (Fin)
open import Cubical.HITs.Sn using (S₊; S₊∙; ptSn)
import Cubical.HITs.SetTruncation as ST
import Cubical.HITs.PropositionalTruncation as T
open import Cubical.Homotopy.Loopspace using (Ω; Ω^_)
open import Cubical.Homotopy.Group.Base
open import Cubical.Algebra.Group.Base using (Group₀; GroupStr)
open import Cubical.Algebra.Group.Morphisms
open import Cubical.Algebra.Group.MorphismProperties
open import Cubical.Algebra.Group.Subgroup using (kerGroup≡)
open import Cubical.Algebra.Group.ZAction using (_ℤ[_]·_; homPresℤ·)
open import StemThree.FiniteFamilyBound using (Bound)
open import StemSeven.ThirdBound using (third)
open import StemSeven.FourthStem using (fourth-stem)
import StemSeven.ThirdChart as Chart
import StemSeven.TorsionTransfer as TT
import StableStems.Range as Range
open import MooreBoundary using (Short; Constant)

open import ThirdTargets public using (Z; A; Maps; K; V; realize)

private
  module R = Range.Stem 3
  module F = Range.Stem 4

  up : GroupEquiv (π'Gr 4 V) (R.G 4)
  up = GroupIso→GroupEquiv (compGroupIso
    (invGroupIso (π'GrIso 4 (realize 6))) (compGroupIso (π'Gr≅πGr 4 ((Ω^ 6) A))
      (compGroupIso step (invGroupIso (π'Gr≅πGr 11 Z)))))
    where
    step : GroupIso (πGr 4 ((Ω^ 6) A)) (πGr 11 Z)
    step = idIso , makeIsGroupHom (λ x y → refl)

  drop : GroupEquiv (π'Gr 4 V) (R.G 0)
  drop = compGroupEquiv {F = π'Gr 4 V} {G = R.G 4} {H = R.G 0} up (invGroupEquiv (R.stabilize 4))

  transfer : {A B : Type₀} → Iso A B → isContr A → isContr B
  transfer i c = Iso.fun i (fst c) , λ y → cong (Iso.fun i) (snd c (Iso.inv i y)) ∙ Iso.sec i y

  stable : isContr (π 13 Z)
  stable = transfer (fst (π'Gr≅πGr 12 Z))
    (transfer (fst (GroupEquiv→GroupIso (F.step 2)))
      (transfer (fst (GroupEquiv→GroupIso (F.step 1))) fourth-stem))

  vanish : (m k : ℕ) → isContr (π (suc m) ((Ω^ k) A)) → isContr (π' (suc m) (Maps k))
  vanish m k p = transfer (fst (π'GrIso m (realize k)))
    (transfer (fst (invGroupIso (π'Gr≅πGr m ((Ω^ k) A)))) p)

  abstract
    short : (n : ℕ) (B : Pointed₀) → isHomogeneous B →
      isContr (π' (suc (suc n)) B) → Short (suc n) (typ B)
    short n B h empty {v} {w} f = T.map read (Iso.fun ST.PathIdTrunc₀Iso
      (isContr→isProp single ST.∣ g ∣₂ ST.∣ const∙ _ _ ∣₂))
      where
      c : v ≡ w
      c = f (ptSn (suc n))
      g : S₊∙ (suc n) →∙ Ω (typ B , v)
      g = (λ x → f x ∙ sym c) , rCancel c
      single : isContr (π' (suc n) (Ω (typ B , v)))
      single = transfer (fst (invGroupIso (π'Gr≅πGr n (Ω (typ B , v)))))
        (transfer (fst (invGroupIso (GrIso-πΩ-π {A = typ B , v} n)))
          (transfer (fst (π'Gr≅πGr (suc n) (typ B , v)))
            (subst (λ X → isContr (π' (suc (suc n)) X)) (h v) empty)))
      read : g ≡ const∙ _ _ → Constant f
      read e = c , λ x → rUnit (f x) ∙ cong (f x ∙_) (sym (lCancel c)) ∙ assoc (f x) (sym c) c
        ∙ cong (_∙ c) (cong (λ u → fst u x) e) ∙ sym (Cubical.Foundations.GroupoidLaws.lUnit c)

abstract
  shortK : Short 8 (typ K)
  shortK = short 7 K (isHomogeneous→∙ (isHomogeneousPath _ _)) (vanish 8 3 stable)

  shortV : Short 5 (typ V)
  shortV = short 4 V (isHomogeneous→∙ (isHomogeneousPath _ _)) (vanish 5 6 stable)

module Cyclic (G : Group₀) (c : TT.Comm G) (e : GroupEquiv G (R.G 0)) where
  private
    module H = GroupStr (snd G)
    module D = TT.Torsion G c 3
    φ = GroupEquiv→GroupHom e

    abstract
      bound : Bound 3 (fst D.group)
      bound n f = T.map (λ { (label , q) → label , λ i j p → kerGroup≡ D.scale
        (sym (snd (TT.eight 1) G (fst (f i)) (snd (f i)))
          ∙ cong (pos (fst (TT.eight 1)) ℤ[ G ]·_) (sym (retEq (fst e) (pos 8 ℤ[ G ]· fst (f i)))
            ∙ cong (invEq (fst e)) (homPresℤ· φ (fst (f i)) (pos 8)
              ∙ q i j p ∙ sym (homPresℤ· φ (fst (f j)) (pos 8))) ∙ retEq (fst e) (pos 8 ℤ[ G ]· fst (f j)))
          ∙ snd (TT.eight 1) G (fst (f j)) (snd (f j))) })
        (third n (fst φ ∘ fst ∘ f))

  abstract
    coordinate : (x : fst G) → pos 3 ℤ[ G ]· x ≡ H.1g → ¬ x ≡ H.1g →
      (y : fst G) → pos 3 ℤ[ G ]· y ≡ H.1g → Σ[ n ∈ Fin 3 ] pos (fst n) ℤ[ G ]· x ≡ y
    coordinate x p nz y q = let i = fst (Chart.On.Inside.chart G x p nz D.scale p bound)
      in invEq i (y , q) , cong fst (secEq i (y , q))

    span : (x : fst G) → pos 3 ℤ[ G ]· x ≡ H.1g → ¬ x ≡ H.1g →
      (y : fst G) → pos 3 ℤ[ G ]· y ≡ H.1g → Σ[ n ∈ ℕ ] pos n ℤ[ G ]· x ≡ y
    span x p nz y q = let n , e = coordinate x p nz y q in fst n , e

    check : (x : fst G) → pos 3 ℤ[ G ]· x ≡ H.1g → ¬ x ≡ H.1g →
      (y : fst G) → Σ[ n ∈ Fin 3 ] pos (fst n) ℤ[ G ]· x ≡ y → Dec (y ≡ H.1g)
    check x p nz y ((0 , _) , e) = yes (sym e)
    check x p nz y ((1 , _) , e) = no (λ z → nz (sym (H.·IdR x) ∙ e ∙ z))
    check x p nz y ((2 , _) , e) = no (λ z → nz (sym (H.·IdR x) ∙ cong (x H.·_) (sym (e ∙ z)) ∙ p))
    check x p nz y ((suc (suc (suc _)) , ()) , e)

    decide : (x : fst G) → pos 3 ℤ[ G ]· x ≡ H.1g → ¬ x ≡ H.1g →
      (y : fst G) → pos 3 ℤ[ G ]· y ≡ H.1g → Dec (y ≡ H.1g)
    decide x p nz y q = check x p nz y (coordinate x p nz y q)

module Bottom = Cyclic (R.G 0) (π'-comm 6) idGroupEquiv
module Target = Cyclic (π'Gr 4 V) (π'-comm 3) drop
