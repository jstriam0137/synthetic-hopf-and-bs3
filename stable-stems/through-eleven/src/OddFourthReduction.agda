{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module OddFourthReduction where

private
  module OddCoordinate where
    -- At 3, a killed suspension forces the second James fibre to
    -- detect the original class or a nonzero odd seventh coordinate.
    open import Cubical.Foundations.Prelude
    open import Cubical.Foundations.Equiv using (invEq; retEq)
    open import Cubical.Foundations.Isomorphism using (Iso)
    open import Cubical.Data.Int.Base using (pos)
    open import Cubical.Data.Nat using (ℕ; ·-assoc; ·-comm; discreteℕ)
      renaming (_·_ to _*_)
    open import Cubical.Data.Nat.Mod using (_mod_; quotient_/_; ≡remainder+quotient)
    open import Cubical.Data.Sum.Base using (_⊎_; inl; inr)
    open import Cubical.Relation.Nullary using (¬_; yes; no)
    open import Cubical.Algebra.Group.Properties using (module GroupTheory)
    open import SmallTorsion using (module Powers)
    open import Cubical.Data.Sigma using (_×_)
    open import Cubical.HITs.Sn.Base using (S₊∙)
    import Cubical.HITs.PropositionalTruncation as T
    open import Cubical.Homotopy.Group.Base using (π'Gr; π'-comm)
    open import Cubical.Algebra.Group.Base using (Group₀; GroupStr)
    open import Cubical.Algebra.Group.Morphisms using (GroupEquiv; IsGroupHom; GroupHom; isInIm; isInKer)
    open import Cubical.Algebra.Group.MorphismProperties using
      (compGroupHom; GroupEquiv→GroupHom; invGroupEquiv; makeIsGroupHom)
    open import Cubical.Algebra.Group.ZAction using (_ℤ[_]·_; homPresℤ·; rUnitℤ·)
    open import Cubical.Algebra.Group.Instances.IntMod using (ℤGroup/_)
    open import StemSeven.Cyclic120 using (module Chart)
    open import StemThree.TwoPrimaryReadout using (multiply)

    open IsGroupHom
    module At {B G X : Group₀} (e : GroupEquiv (ℤGroup/ 120) B)
        (top : GroupHom G B) (i : GroupHom G X)
        (g : fst X) (period : pos 240 ℤ[ X ]· g ≡ GroupStr.1g (snd X))
        (u : fst G) (three : pos 3 ℤ[ G ]· u ≡ GroupStr.1g (snd G)) (low : isInKer top u)
        (z : fst G) (mark : fst top z ≡ pos 2 ℤ[ B ]· Chart.generator 119 B e)
        (n m : ℕ) (t : pos n ℤ[ X ]· g ≡ fst i u) (v : pos m ℤ[ X ]· g ≡ fst i z) where
      module C = Chart 119 B e
      module U = GroupStr (snd B)
      module H = GroupStr (snd G)
      module R = GroupStr (snd X)
      y = fst i u
      d = (pos n ℤ[ G ]· z) H.· H.inv (pos m ℤ[ G ]· u)
      abstract
        cross : isInKer i d
        cross = pres· (snd i) _ _ ∙ cong₂ R._·_
          (homPresℤ· i z (pos n) ∙ cong (pos n ℤ[ X ]·_) (sym v)
          ∙ sym (multiply X g n m) ∙ cong (λ k → pos k ℤ[ X ]· g) (·-comm n m)
          ∙ multiply X g m n ∙ cong (pos m ℤ[ X ]·_) t ∙ sym (homPresℤ· i u (pos m)))
          (presinv (snd i) _) ∙ R.·InvR _

        residue : pos 40 ℤ[ B ]· fst top d ≡ U.1g → (80 * n) mod 120 ≡ 0
        residue r = C.detect (80 * n)
          (cong (λ l → pos l ℤ[ B ]· C.generator)
            (sym (·-assoc 40 2 n) ∙ cong (40 *_) (·-comm 2 n) ∙ ·-assoc 40 n 2)
          ∙ multiply B C.generator (40 * n) 2
          ∙ cong (pos (40 * n) ℤ[ B ]·_) (sym mark)
          ∙ multiply B (fst top z) 40 n
          ∙ cong (pos 40 ℤ[ B ]·_) (sym (homPresℤ· top z (pos n)) ∙ sym high) ∙ r)
          where
          high : fst top d ≡ fst top (pos n ℤ[ G ]· z)
          high = pres· (snd top) _ _ ∙ cong (fst top (pos n ℤ[ G ]· z) U.·_)
            (presinv (snd top) _ ∙ cong U.inv (homPresℤ· top u (pos m)
              ∙ cong (pos m ℤ[ B ]·_) low ∙ rUnitℤ· B (pos m))
              ∙ GroupTheory.inv1g B) ∙ U.·IdR _

        vanish : (80 * n) mod 120 ≡ 0 → isInKer i u
        vanish r = sym (R.·IdR _) ∙ Powers.difference X y 1 159 large
          (Powers.multiple X y 53 3 (sym (homPresℤ· i u (pos 3))
            ∙ cong (fst i) three ∙ pres1 (snd i)))
          where
          q₀ : ℕ
          q₀ = quotient (80 * n) / 120
          divide : 160 * n ≡ q₀ * 240
          divide = sym (·-assoc 2 80 n) ∙ cong (2 *_)
            (sym (≡remainder+quotient 120 (80 * n))
              ∙ cong (λ l → l Cubical.Data.Nat.+ (120 * q₀)) r)
              ∙ ·-assoc 2 120 q₀ ∙ ·-comm 240 q₀
          large : pos 160 ℤ[ X ]· y ≡ R.1g
          large = cong (pos 160 ℤ[ X ]·_) (sym t) ∙ sym (multiply X g 160 n)
            ∙ cong (λ l → pos l ℤ[ X ]· g) divide ∙ Powers.multiple X g q₀ 240 period

      cases : isInKer i u ⊎ (Σ[ a ∈ fst G ] isInKer i a × (¬ (pos 40 ℤ[ B ]· fst top a ≡ U.1g)))
      cases with discreteℕ ((80 * n) mod 120) 0
      ... | yes r = inl (vanish r)
      ... | no f = inr (d , cross , λ l → f (residue l))

-- At 3, a killed suspension forces the second James fibre to
-- detect the original class or a nonzero odd seventh coordinate.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Equiv using (invEq; retEq)
open import Cubical.Foundations.Isomorphism using (Iso)
open import Cubical.Data.Int.Base using (pos)
open import Cubical.Data.Nat using (ℕ; ·-assoc; ·-comm; discreteℕ)
  renaming (_·_ to _*_)
open import Cubical.Data.Nat.Mod using (_mod_; quotient_/_; ≡remainder+quotient)
open import Cubical.Data.Sum.Base using (_⊎_; inl; inr)
open import Cubical.Relation.Nullary using (¬_; yes; no)
open import Cubical.Algebra.Group.Properties using (module GroupTheory)
open import SmallTorsion using (module Powers)
open import Cubical.Data.Sigma using (_×_)
open import Cubical.HITs.Sn.Base using (S₊∙)
import Cubical.HITs.PropositionalTruncation as T
open import Cubical.Homotopy.Group.Base using (π'Gr; π'-comm)
open import Cubical.Algebra.Group.Base using (GroupStr)
open import Cubical.Algebra.Group.Morphisms using (IsGroupHom; GroupHom; isInIm; isInKer)
open import Cubical.Algebra.Group.MorphismProperties using
  (compGroupHom; GroupEquiv→GroupHom; invGroupEquiv; makeIsGroupHom)
open import Cubical.Algebra.Group.ZAction using (_ℤ[_]·_; homPresℤ·; rUnitℤ·)
open import StemSeven.FourthStem using (q; chart)
open import StemSeven.Cyclic120 using (module Chart)
open import StemThree.TwoPrimaryReadout using (multiply)
open import UnstableClient using (fourteen-seven)
open import MarkedSeventh using (seventh-stem)
open import SevenFibreHopf using (module Adj)
open import FiveFibre using (James; Agreement)
open import QuaternionicImage using (B; D; G; F; E₃; E₄; desuspend)
import UnstableQuaternion as Split
import FourthFibre

open IsGroupHom
module Coordinates where
  module A = Split.Given q chart 12
  module U = GroupStr (snd B)
  module Y = GroupStr (snd D)
  module Z = GroupStr (snd F)
  module C = Chart 119 B fourteen-seven
  module V = Chart 239 (π'Gr 15 (S₊∙ 9)) (seventh-stem 0)
  σ = pos 2 ℤ[ B ]· C.generator
  e = fst A.splitting
  top : GroupHom G B
  top = compGroupHom (GroupEquiv→GroupHom (invGroupEquiv A.splitting))
    (fst , makeIsGroupHom (λ _ _ → refl))
  bottom : GroupHom G D
  bottom = compGroupHom (GroupEquiv→GroupHom (invGroupEquiv A.splitting))
    (snd , makeIsGroupHom (λ _ _ → refl))

  abstract
    tail : (d : fst D) → invEq e (fst E₃ d) ≡ (U.1g , d)
    tail d = cong (invEq e) (sym (A.formula U.1g d
      ∙ cong (λ x → GroupStr._·_ (snd G) x (fst E₃ d)) (pres1 (snd A.post))
      ∙ GroupStr.·IdL (snd G) _)) ∙ retEq e _

    relation : T.∥ Σ[ z ∈ fst G ] (fst top z ≡ σ) × isInKer E₄ z ∥₁
    relation = T.map (λ { (d , p) → fst e (σ , Y.inv d) , cong fst (retEq e _) ,
      cong (fst E₄) (A.formula σ (Y.inv d)) ∙ pres· (snd E₄) _ _
        ∙ cong (fst E₄ (fst A.post σ) Z.·_) (presinv (snd (compGroupHom E₃ E₄)) d
          ∙ cong Z.inv p) ∙ Z.·InvR _ }) (desuspend C.generator)

open Coordinates

module Test (h : James) (p : Agreement h) where
    module J = FourthFibre.On h p
    module S = Adj (S₊∙ 8) 14
    X = π'Gr 13 J.F.fib
    i = J.include
    b = compGroupHom S.down (J.F.B→fib 13)
    g = fst b V.generator
    project = J.G.fib→A 13

    abstract
      period : pos 240 ℤ[ X ]· g ≡ GroupStr.1g (snd X)
      period = sym (homPresℤ· b V.generator (pos 240))
        ∙ cong (fst b) (V.period V.generator) ∙ pres1 (snd b)

      covers : (u : fst G) → isInKer E₄ u →
        T.∥ Σ[ n ∈ ℕ ] pos n ℤ[ X ]· g ≡ fst i u ∥₁
      covers u k = T.map (λ { (a , t) → fst (invEq (fst (seventh-stem 0)) (fst S.up a)) ,
        sym (homPresℤ· b V.generator (pos (fst (invEq (fst (seventh-stem 0)) (fst S.up a))))) ∙ cong (fst b) (V.generates (fst S.up a))
          ∙ cong (fst (J.F.B→fib 13)) (Iso.ret (fst S.adj) a) ∙ t }) (J.boundary u k)

    module R = GroupStr (snd X)
    module H = GroupStr (snd G)
    Top = Σ[ a ∈ fst J.B ] ¬ (pos 40 ℤ[ B ]· fst top (fst project a) ≡ U.1g)
    Low : fst D → Type₀
    Low x = Σ[ a ∈ fst J.B ] fst project a ≡ fst E₃ x

    private
      or : (x : fst D) → isInKer i (fst E₃ x) ⊎
        (Σ[ a ∈ fst G ] isInKer i a × (¬ (pos 40 ℤ[ B ]· fst top a ≡ U.1g)))
        → T.∥ Low x ⊎ Top ∥₁
      or x (inl r) = T.map inl (J.G.Ker-A→B⊂Im-fib→A 13 (fst E₃ x) r)
      or x (inr (d , r , f)) = T.map (λ { (a , w) → inr (a , λ l →
        f (cong (λ z → pos 40 ℤ[ B ]· fst top z) (sym w) ∙ l)) })
        (J.G.Ker-A→B⊂Im-fib→A 13 d r)

    abstract
      obstruction : (x : fst D) → pos 3 ℤ[ D ]· x ≡ Y.1g →
        isInKer E₄ (fst E₃ x) → T.∥ Low x ⊎ Top ∥₁
      obstruction x three k = T.rec T.squash₁ (λ { (z , a , r) → T.rec2 T.squash₁
        (λ { (n , t) (m , v) → or x (OddCoordinate.At.cases fourteen-seven top i g period (fst E₃ x)
          (sym (homPresℤ· E₃ x (pos 3)) ∙ cong (fst E₃) three ∙ pres1 (snd E₃))
          (cong fst (tail x)) z a n m t v) })
        (covers _ k) (covers z r) }) relation
