{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module DetectedDyadicAxis where

-- To adjoin a cyclic factor it suffices to separate its midpoint
-- from the involutions on the preceding factors. The tests may use
-- different projections, so no independence checks on general
-- multiples or enumeration of all the residues are necessary.
open import Cubical.Foundations.Prelude
open import Cubical.Data.Nat using (ℕ; suc; zero; _+_; _·_; _^_)
open import Cubical.Data.Sum.Base using (inl; inr; _⊎_)
open import Cubical.Data.Sigma using (≡-×)
open import Cubical.Relation.Nullary using (¬_)
import Cubical.Data.Empty as Empty
open import Cubical.Algebra.Group.Base using (GroupStr; Group₀)
open import Cubical.Algebra.Group.Morphisms
open import Cubical.Algebra.Group.MorphismProperties
open import Cubical.Algebra.Group.DirProd using (DirProd)
open import StemSeven.TorsionTransfer using (Comm)
open import CyclicStabilization using (combine)
open import DyadicPowers using (dyadic; size)
open import Cubical.Algebra.Group.Instances.IntMod using (ℤGroup/_)
open import Cubical.Algebra.Group.ZAction using (_ℤ[_]·_; homPresℤ·)
open import Cubical.Data.Int.Base using (pos)
open import Cubical.Data.Fin.Arithmetic using (+ₘ-comm)
open import StemThree.CyclicPower using (module Generated)
open import ThreeByThree using (Period; send)
import CyclicInvolutionLine
open IsGroupHom
private
  module S (G : Group₀) = GroupStr (snd G)

Faithful : {G K : Group₀} → GroupHom K G → Type₀
Faithful {K = K} f = (u : fst K) → isInKer f u → dyadic K 1 u ≡ S.1g K → u ≡ S.1g K

Invisible : {G K Y : Group₀} → GroupHom K G → GroupHom G Y → Type₀
Invisible {K = K} f p = (u : fst K) → dyadic K 1 u ≡ S.1g K → isInKer p (fst f u)

module Axis (r m : ℕ) (e : 2 · r ≡ 2 + m)
    {G : Group₀} (x : fst G) (order : Period (2 + m) G x) where
  module L = Generated G x (suc m) order
  f = L.hom
  private
    module W = GroupStr (snd G)
    C = ℤGroup/ (2 + m)
    module V = GroupStr (snd C)
    module P = CyclicInvolutionLine.At {C} +ₘ-comm (suc m) r idGroupEquiv e

    abstract
      cases : (u : fst C) → dyadic C 1 u ≡ V.1g → (u ≡ V.1g) ⊎ (u ≡ P.involution)
      cases u t with P.cases (u , cong (u V.·_) (V.·IdR u) ∙ t)
      ... | inl p = inl (cong fst p)
      ... | inr p = inr (cong fst p)

      mark : fst f P.involution ≡ pos r ℤ[ G ]· x
      mark = homPresℤ· f P.C.generator (pos r) ∙ cong (pos r ℤ[ G ]·_) (W.·IdR x)

  abstract
    base : ¬ ((pos r ℤ[ G ]· x) ≡ W.1g) → Faithful f
    base large u h q with cases u q
    ... | inl t = t
    ... | inr t = Empty.rec (large (sym mark ∙ cong (fst f) (sym t) ∙ h))

    invisible : {Y : Group₀} (p : GroupHom G Y) → isInKer p ((pos r ℤ[ G ]· x)) → Invisible f p
    invisible p v u q with cases u q
    ... | inl t = cong (fst p) (cong (fst f) t ∙ pres1 (snd f)) ∙ pres1 (snd p)
    ... | inr t = cong (fst p) (cong (fst f) t ∙ mark) ∙ v

  module Add {K : Group₀} (c : Comm G) (g : GroupHom K G) where
    sum = combine c f g
    abstract
      vanishes : {Y : Group₀} (p : GroupHom G Y) → isInKer p ((pos r ℤ[ G ]· x)) →
        Invisible g p → Invisible sum p
      vanishes {Y} p v z (u , w) t = pres· (snd p) _ _
        ∙ cong₂ (S._·_ Y) (invisible p v u (cong fst t)) (z w (cong snd t)) ∙ S.·IdR Y _

      detect : {Y : Group₀} (p : GroupHom G Y) → ¬ isInKer p ((pos r ℤ[ G ]· x)) →
        Invisible g p → Faithful g → Faithful sum
      detect {Y} p live z suf (u , w) h t with cases u (cong fst t)
      ... | inl a = ≡-× a (suf w (sym (W.·IdL _) ∙ cong (W._· fst g w)
        (sym (cong (fst f) a ∙ pres1 (snd f))) ∙ h) (cong snd t))
      ... | inr a = Empty.rec (live (cong (fst p) (sym (cong (fst f) a ∙ mark))
        ∙ sym (S.·IdR Y _) ∙ cong (S._·_ Y (fst p (fst f u))) (sym (z w (cong snd t)))
        ∙ sym (pres· (snd p) _ _) ∙ cong (fst p) h ∙ pres1 (snd p)))

open import Cubical.Foundations.Equiv using (_≃_; retEq; invEq)
open import Cubical.Data.Fin.Base using (Fin)
import Cubical.HITs.PropositionalTruncation as T
open import Cubical.Algebra.Group.Subgroup using (kerGroup≡)
open import StemSeven.TorsionTransfer using (module Torsion)
open import StemThree.FiniteFamilyBound using (Bound)
open import StemThree.BoundExhaustion using (exhausts)
open import StemThree.TwoPrimaryReadout using (multiply)

module Full {G K : Group₀} (c : Comm G) (r m : ℕ) (e : Fin m ≃ fst K)
    (period : (v : fst K) → Period (2 ^ r) K v) (f : GroupHom K G) (h : Faithful f)
    (bound : Bound m (fst (Torsion.group G c (2 ^ r)))) where
  module A = Torsion G c (2 ^ r)
  private
    module V = GroupStr (snd K)
    module W = GroupStr (snd G)
    axis : GroupHom K A.group
    fst axis v = fst f v , send {n = 2 ^ r} f v (period v)
    snd axis = makeIsGroupHom λ i j → kerGroup≡ A.scale (pres· (snd f) i j)

    abstract
      reduce : (k : ℕ) (u : fst K) → isInKer f u → Period (2 ^ k) K u → u ≡ V.1g
      reduce zero u p t = sym (V.·IdR u) ∙ t
      reduce (suc k) u p t = reduce k u p (h v
        (homPresℤ· f u (pos (2 ^ k)) ∙ cong (pos (2 ^ k) ℤ[ G ]·_) p
          ∙ Cubical.Algebra.Group.ZAction.rUnitℤ· G _)
        (cong (v V.·_) (sym (V.·IdR v)) ∙ sym (multiply K u 2 (2 ^ k)) ∙ t))
        where
        v : fst K
        v = pos (2 ^ k) ℤ[ K ]· u

      mono : isInjective axis
      mono v p = reduce r v (cong fst p) (period v)

      onto : isSurjective axis
      onto x = T.map (λ { (v , t) → fst e v , t }) (exhausts bound
        (λ i → fst axis (fst e i)) (λ {i} {j} p → sym (retEq e i) ∙ cong (invEq e)
          (isInjective→isMono axis mono p) ∙ retEq e j) x)

  chart : GroupEquiv K A.group
  chart = BijectionIsoToGroupEquiv (bijIso axis mono onto)
