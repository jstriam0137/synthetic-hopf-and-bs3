{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module TenthRestrictions where

-- The subgroups killed by 2 and 4 in C_m × C₂ × C₃.
-- First restrict the cyclic axis, then transfer along an arbitrary chart.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Equiv using (invEq; retEq; secEq; isEquiv; isPropIsEquiv; rCancelIsEquiv; _≃_)
open import Cubical.Foundations.Isomorphism using (Iso; invIso; isoToEquiv; iso)
open import Cubical.Data.Nat using (ℕ; suc; _·_)
open import Cubical.Data.Int.Base using (pos)
open import Cubical.Data.Fin.Base using (Fin)
open import Cubical.Data.Fin.Arithmetic using (+ₘ-comm)
open import Cubical.Data.Sigma using (≡-×)
open import Cubical.Data.Unit using (tt)
import Cubical.HITs.PropositionalTruncation as T
open import Cubical.Algebra.Group.Base using (Group₀; GroupStr)
open import Cubical.Algebra.Group.DirProd using (DirProd)
open import Cubical.Algebra.Group.Instances.IntMod using (ℤGroup/_)
open import Cubical.Algebra.Group.Morphisms using (IsGroupHom; GroupEquiv; GroupHom; isMono)
open import Cubical.Algebra.Group.MorphismProperties using
  (makeIsGroupHom; idGroupEquiv; GroupEquiv→GroupHom; invGroupEquiv; GroupIso→GroupEquiv)
open import Cubical.Algebra.Group.Subgroup using (kerGroup≡)
open import Cubical.Algebra.Group.ZAction using (_ℤ[_]·_; homPresℤ·; rUnitℤ·)
open import StemSeven.TorsionTransfer using (Comm; module Torsion; Inverse)
open import StemSeven.Cyclic120 using (module Chart)
open import StemThree.FiniteFamilyBound using (Bound)
open import StemThree.BoundTransfers using (fin-bound; equivalence-bound)
open import StemThree.BoundExhaustion using (finite-equivalence)
open import ThreeByThree using (send; Period)
import CyclicSubgroup
open IsGroupHom

C = ℤGroup/_
Binary : ℕ → Group₀
Binary m = DirProd (C m) (C 2)
Full : ℕ → Group₀
Full m = DirProd (C m) (DirProd (C 2) (C 3))

abstract
  -- Injections between sets of the same known finite size are
  -- equivalences without having to choose either enumeration.
  complete : {G H : Group₀} {m : ℕ} (f : GroupHom G H) → isMono f →
    T.∥ Fin m ≃ fst G ∥₁ → T.∥ Fin m ≃ fst H ∥₁ → isEquiv (fst f)
  complete {G} {H} {m} f mono g h = T.rec2 (isPropIsEquiv _) (λ e d →
    rCancelIsEquiv (fst f) (fst e)
      (finite-equivalence (GroupStr.is-set (snd H)) (equivalence-bound d (fin-bound m))
        (λ i → fst f (fst e i)) (λ {i} {j} q → sym (retEq e i)
          ∙ cong (invEq e) (mono {fst e i} {fst e j} q) ∙ retEq e j))
      (snd e)) g h

module Restrict (k m N : ℕ) (size : suc (suc k) · suc m ≡ suc (suc N))
  (two : (a : fst (C 2)) → Period (suc (suc k)) (C 2) a)
  (coprime : Inverse 3 (suc (suc k)))
  {G : Group₀} (comm : Comm G) (e : GroupEquiv (Full (suc (suc N))) G) where

  private
    n = suc (suc k)
    M = suc (suc N)
    U = Full M
    module A = GroupStr (snd G)
    module X = Torsion G comm n
    module Y = Torsion (C M) +ₘ-comm n
    module H = CyclicSubgroup.Factor k m (suc N) size (C M) +ₘ-comm (pos (suc m) ℤ[ C M ]· (1 , tt))
    module K = H.Marked T.∣ idGroupEquiv , refl ∣₁

    first : GroupHom U (C M)
    first = fst , makeIsGroupHom (λ _ _ → refl)
    last : GroupHom U (C 3)
    last = (λ v → snd (snd v)) , makeIsGroupHom (λ _ _ → refl)
    up = GroupEquiv→GroupHom e
    down = GroupEquiv→GroupHom (invGroupEquiv e)
    embed : GroupHom (Binary n) U
    fst embed (i , j) = fst (fst (fst K.chart) i) , j , (0 , tt)
    snd embed = makeIsGroupHom λ x y → ≡-× (cong fst (pres· (snd K.chart) (fst x) (fst y))) refl

    abstract
      period : (a : fst (Binary n)) → Period n U (fst embed a)
      period a = ≡-× (homPresℤ· first (fst embed a) (pos n)
          ∙ snd (fst (fst K.chart) (fst a)))
        (≡-× (homPresℤ· middle (fst embed a) (pos n) ∙ two (snd a))
          (homPresℤ· last (fst embed a) (pos n) ∙ rUnitℤ· (C 3) (pos n)))
        where
        middle : GroupHom U (C 2)
        middle = (λ v → fst (snd v)) , makeIsGroupHom (λ _ _ → refl)

      zero : (y : fst X.group) → fst last (fst down (fst y)) ≡ (0 , tt)
      zero y = sym (snd coprime (C 3) _ (Chart.period 2 (C 3) idGroupEquiv _))
         ∙ cong (pos (fst coprime) ℤ[ C 3 ]·_) (send {n = n} last _
            (send {n = n} down (fst y) (snd y))) ∙ rUnitℤ· (C 3) _

    read : fst X.group → fst Y.group
    read (y , p) = fst first (fst down y) , send {n = n} first _ (send {n = n} down y p)

    f : fst (Binary n) → fst X.group
    f a = fst up (fst embed a) , send {n = n} up _ (period a)
    g : fst X.group → fst (Binary n)
    g y = invEq (fst K.chart) (read y) , fst (snd (fst down (fst y)))

    abstract
      sec : (y : fst X.group) → f (g y) ≡ y
      sec y = kerGroup≡ X.scale (cong (fst up)
        (≡-× (cong fst (secEq (fst K.chart) (read y))) (≡-× refl (sym (zero y)))) ∙ secEq (fst e) (fst y))

      ret : (a : fst (Binary n)) → g (f a) ≡ a
      ret a = ≡-× (cong (invEq (fst K.chart)) (kerGroup≡ Y.scale
        (cong fst (retEq (fst e) (fst embed a)))) ∙ retEq (fst K.chart) (fst a))
        (cong (λ y → fst (snd y)) (retEq (fst e) (fst embed a)))

  chart : GroupEquiv (Binary n) X.group
  chart = GroupIso→GroupEquiv (iso f g sec ret , makeIsGroupHom λ a b → kerGroup≡ X.scale
    (cong (fst up) (pres· (snd embed) a b) ∙ pres· (snd up) _ _))

  abstract
    coordinates : (i : Fin n) (j : Fin 2) →
      fst (fst (fst chart) (i , j)) ≡ fst up (pos (fst i) ℤ[ C M ]· (pos (suc m) ℤ[ C M ]· (1 , tt)) , j , (0 , tt))
    coordinates i j = cong (fst up) (≡-×
      (homPresℤ· inclusion _ (pos (fst i))) refl)
      where
      inclusion : GroupHom Y.group (C M)
      inclusion = fst , makeIsGroupHom (λ _ _ → refl)
