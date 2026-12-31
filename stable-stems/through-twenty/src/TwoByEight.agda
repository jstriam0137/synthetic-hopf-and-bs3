{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module TwoByEight where

-- In a chart C₂ × C₈ₘ, the subgroup killed by eight has size
-- sixteen. Its subgroup of doubles has four elements, and the
-- nonzero fourth power is independent of the chosen chart.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Equiv using (invEq; secEq; retEq)
open import Cubical.Data.Nat using (ℕ; suc; _·_; snotz)
open import Cubical.Data.Int.Base using (pos)
open import Cubical.Data.Fin.Base using (Fin; fzero; fone)
open import Cubical.Data.Fin.Arithmetic using (+ₘ-comm)
open import Cubical.Data.Sigma using (≡-×; _×_)
open import Cubical.Relation.Nullary using (¬_)
import Cubical.HITs.PropositionalTruncation as T
open import Cubical.Algebra.Group.Base using (Group₀; GroupStr)
open import Cubical.Algebra.Group.Morphisms
open import Cubical.Algebra.Group.MorphismProperties
open import Cubical.Algebra.Group.Subgroup using (kerGroup≡)
open import Cubical.Algebra.Group.DirProd using (DirProd)
open import Cubical.Algebra.Group.Instances.IntMod using (ℤGroup/_)
open import Cubical.Algebra.Group.ZAction using (_ℤ[_]·_; homPresℤ·; rUnitℤ·)
open import StemSeven.TorsionTransfer using (Comm; module Torsion)
open import StemSeven.Cyclic120 using (module Chart)
open import StemThree.FiniteFamilyBound using (Bound; pair-label; pair-label-injective)
open import StemThree.TwoPrimaryReadout using (multiply)
open import ThreeByThree using (send; Period)
import CyclicSubgroupChart
open IsGroupHom

C = ℤGroup/_
K = DirProd (C 2) (C 8)

module On {G : Group₀} (cg : Comm G) (r n : ℕ) (size : 8 · suc r ≡ suc n)
  (e : GroupEquiv (DirProd (C 2) (C (suc n))) G) where
  private module Q = Torsion G cg 8
  private
    module A = GroupStr (snd G)
    M = C (suc n)
    L = DirProd (C 2) M
    f = GroupEquiv→GroupHom e
    g = GroupEquiv→GroupHom (invGroupEquiv e)
    module V = CyclicSubgroupChart.At {G = M} +ₘ-comm 6 r n size idGroupEquiv
    inject : GroupHom V.B.group M
    inject = fst , makeIsGroupHom (λ _ _ → refl)
    post = compGroupHom (GroupEquiv→GroupHom V.chart) inject
    inc = GroupHomDirProd (idGroupHom {G = C 2}) post
    h = compGroupHom inc f

    abstract
      even : (m : ℕ) (i : Fin 2) → Period (m · 2) (C 2) i
      even m i = multiply (C 2) i m 2 ∙ cong (pos m ℤ[ C 2 ]·_) (Chart.period 1 _ idGroupEquiv i)
        ∙ rUnitℤ· (C 2) (pos m)
      two : (x : fst L) → Period (suc n) L x
      two (i , j) = ≡-× (homPresℤ· pr (i , j) (pos (suc n))
          ∙ cong (λ k → pos k ℤ[ C 2 ]· i) (sym size ∙ Cubical.Data.Nat.·-comm 8 (suc r))
          ∙ multiply (C 2) i (suc r) 8 ∙ cong (pos (suc r) ℤ[ C 2 ]·_) (even 4 i)
          ∙ rUnitℤ· (C 2) (pos (suc r)))
        (homPresℤ· second (i , j) (pos (suc n)) ∙ Chart.period n M idGroupEquiv j)
        where
        pr : GroupHom L (C 2)
        pr = fst , makeIsGroupHom λ _ _ → refl
        second : GroupHom L M
        second = snd , makeIsGroupHom λ _ _ → refl

    into : GroupHom K Q.group
    fst into (i , j) = fst h (i , j) , send {n = 8} f (fst inc (i , j))
      (≡-× (even 4 i) (snd (fst (fst V.chart) j)))
    snd into = makeIsGroupHom λ x y → kerGroup≡ Q.scale (pres· (snd h) x y)

    abstract
      mono : isInjective into
      mono (i , j) p = ≡-× (cong fst t)
        (sym (retEq (fst V.chart) j) ∙ cong (invEq (fst V.chart))
          (kerGroup≡ V.B.scale (cong snd t) ∙ sym (pres1 (snd V.chart))) ∙ retEq (fst V.chart) fzero)
        where
        t : fst inc (i , j) ≡ GroupStr.1g (snd L)
        t = sym (retEq (fst e) _) ∙ cong (fst g) (cong fst p ∙ sym (pres1 (snd e))) ∙ retEq (fst e) _

      onto : isSurjective into
      onto (x , p) = let
        y = fst g x
        z = snd y , cong snd (send {n = 8} g x p)
        in T.∣ (fst y , invEq (fst V.chart) z) ,
          kerGroup≡ Q.scale (cong (fst f) (≡-× refl (cong fst (secEq (fst V.chart) z))) ∙ secEq (fst e) x) ∣₁

  chart : GroupEquiv K Q.group
  chart = BijectionIsoToGroupEquiv (bijIso into mono onto)

  line : GroupHom (C 8) G
  line = compGroupHom ((λ j → fzero , j) , makeIsGroupHom (λ _ _ → refl)) h
  unit = fst line fone
  q = pos 4 ℤ[ G ]· unit

  abstract
    exponent : (x : fst G) → Period (suc n) G x
    exponent x = subst (Period (suc n) G) (secEq (fst e) x) (send {n = suc n} f _ (two (fst g x)))

    bound : Bound 16 (fst Q.group)
    bound k u = T.∣ (λ i → pair-label (invEq (fst chart) (u i))) ,
      (λ i j p → sym (secEq (fst chart) (u i)) ∙ cong (fst (fst chart))
        (pair-label-injective {2} {8} {invEq (fst chart) (u i)} {invEq (fst chart) (u j)} p)
        ∙ secEq (fst chart) (u j)) ∣₁

    period : Period 8 G unit
    period = snd (fst (fst chart) (fzero , fone))

    twice : Period 2 G q
    twice = sym (multiply G unit 2 4) ∙ period

    distinct : isMono line
    distinct {i} {j} t = cong snd (sym (retEq (fst chart) (fzero , i))
      ∙ cong (invEq (fst chart)) (kerGroup≡ Q.scale t) ∙ retEq (fst chart) (fzero , j))

    live : ¬ (q ≡ A.1g)
    live p = snotz (cong fst (distinct {pos 4 ℤ[ C 8 ]· fone} {fzero}
      (homPresℤ· line fone (pos 4) ∙ p ∙ sym (pres1 (snd line)))))
