{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality #-}
module FifthBoundaryTest where

-- Triple suspensions and the exceptional product σ₉ν₁₆ generate
-- π₁₉(S⁹). Test their James boundaries after multiplication by 15.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.Pointed.Homogeneous
open import Cubical.Foundations.Isomorphism using (Iso; isoFunInjective)
open import Cubical.Data.Nat using (ℕ; suc)
open import Cubical.Data.Unit using (tt)
open import Cubical.Data.Int.Base using (pos)
open import Cubical.Data.Sum.Base using (_⊎_; inl; inr)
open import Cubical.Data.Sigma using (_×_)
open import Cubical.HITs.Sn using (S₊∙)
import Cubical.HITs.SetTruncation as S
import Cubical.HITs.PropositionalTruncation as T
open import Cubical.Homotopy.Loopspace using (Ω)
open import Cubical.Homotopy.Group.Base using (π'; π'Gr; π'∘∙Hom; 1π')
open import Cubical.Homotopy.Group.SuspensionMap using (suspMap; suspMapπ'Hom; bot□)
open import Cubical.Algebra.Group.Base using (GroupStr; Group₀)
open import Cubical.Algebra.Group.Morphisms using (GroupHom; isInIm; isInKer; isSurjective; IsGroupHom)
open import Cubical.Algebra.Group.MorphismProperties using (compGroupHom; GroupEquiv→GroupHom)
open import Cubical.Algebra.Group.ZAction using (_ℤ[_]·_; homPresℤ·; rUnitℤ·)
open import Cubical.Algebra.Group.Properties using (module GroupTheory)

open import Cubical.Homotopy.Group.Base using (π'-comm)
open import StableSecond using (second-stem)
open import StemSeven.Cyclic120 using (module Chart)
open import HopfKernel.Brunerie using (module Quaternionic)
open import SevenFibreHopf using (module Adj)
open import FiveFibre using (James; Agreement)
open import StemSeven.TorsionTransfer using (module Torsion; inverse)
open import StemThree.TwoPrimaryReadout using (multiply)
open import Cubical.Homotopy.Connected using (isConnectedSubtr)
open import Cubical.Functions.Embedding using (isEquiv→isEmbedding)
open import FibreCohomology using (fibre)
open import LoopDetection using (Mod)
open import Cubical.Foundations.Equiv using (invEq; secEq)
open import ThreeByThree using (send)
open import RelativeRoots using (module Along)
open import TenthSuspensions using () renaming (A to Ten)
open import TenthDescent using (E₆; onto-six)
open import OctonionicSquare using (module Tenth)
open import NullHopf using (s₉; at-nine)
open import LowProducts using (ν)
open import MarkedSeventh using (seventh-stem-at-one)
import TenthOddCriterion
import MuClassification as M
import TenthCharts as Charts
import EtaOddLift
import NineJamesDetection as Detection
import StableStems.SeventhRange
import FiveFibreCore
import FiveRestriction as Restr
import FiveColumns
import JamesSixteen
import JamesEighteen
import FiveFibre
import StemSeven.EtaPre as P
import EtaAdjointBoundary
import EtaFourFibre
open IsGroupHom
module W = Quaternionic

A = π'Gr 16 (S₊∙ 4)
E = suspMapπ'Hom {A = S₊∙ 4} 16
up = compGroupHom E₆ Tenth.double

private
  module A = GroupStr (snd A)
  module X = Adj (S₊∙ 4) 6
  module R = Adj (S₊∙ 4) 16
  module N = GroupStr (snd (Ten 9))

module Test {C : Group₀} (f : GroupHom A C)
  (two : (x : fst A) → isInKer f (pos 2 ℤ[ A ]· x))
  (square : (v : S₊∙ 16 →∙ S₊∙ 6) → isInKer f (fst (P.With.At.by v (S₊∙ 4)) W.square))
  (product : (v : π' 14 (S₊∙ 4)) → isInKer f (fst (P.With.At.by (ν 8) (S₊∙ 4)) v)) where
  private module C = GroupStr (snd C)

  module On (h : James) (p : Agreement h) where
    module V = EtaFourFibre.On h p
    open V using (module F; module G)
    include = G.A→B 16
    open FiveFibre.On h p using (j)
    module B = EtaAdjointBoundary.On {X = S₊∙ 9} h
    private
      K = π'Gr 16 F.fib
      H = π'Gr 5 G.fib
      Y = π'Gr 6 F.fib
      module K = GroupStr (snd K)
      g = F.fib→A 6
      i = G.A→B 6
      d = B.δ 16
      scale = Torsion.scale K (π'-comm 15 {A = F.fib}) 15
      δ = compGroupHom d scale
      Good : fst (Ten 9) → Type₀
      Good x = T.∥ Σ[ a ∈ fst A ] isInKer f a × (fst include a ≡ fst δ x) ∥₁

      abstract
        compare : (x : fst W.G) → fst W.E x ≡ fst X.up (fst g (fst i x))
        compare = S.elim (λ _ → S.isSetPathImplicit) λ u →
          cong S.∣_∣₂ (bot□ {A = S₊∙ 4} 6 u)
          ∙ cong (fst X.up) (cong S.∣_∣₂ (→∙Homogeneous≡ (isHomogeneousPath _ _) refl))

        onto : isSurjective (compGroupHom i g)
        onto y = T.map (λ { (v , q) → v , isoFunInjective (fst X.adj) _ _ (sym (compare v) ∙ q) })
          (W.suspension-onto (fst X.up y))


        roots : (x : fst H) → T.∥ Σ[ y ∈ fst H ] pos 8 ℤ[ H ]· y ≡ x ∥₁
        roots x = T.rec T.squash₁ (λ { (v , t) → T.rec T.squash₁ (λ { (w , q) →
          T.map (λ { (u , r) → u , multiply H u 2 4 ∙ cong (pos 2 ℤ[ H ]·_)
            (multiply H u 2 2 ∙ cong (pos 2 ℤ[ H ]·_) r ∙ q) ∙ t })
            (V.halves₆ w) }) (V.halves₆ v) }) (V.halves₆ x)

        period : (v : S₊∙ 16 →∙ S₊∙ 6) → (a : fst Y) →
          isInKer (compGroupHom (P.With.At.by v F.fib) scale) (pos 8 ℤ[ Y ]· a)
        period v a = let b = P.With.At.by v F.fib in
          cong (fst scale) (homPresℤ· b a (pos 8)) ∙ sym (multiply K (fst b a) 15 8)
          ∙ multiply K (fst b a) 5 24
          ∙ cong (pos 5 ℤ[ K ]·_) (orders a) ∙ rUnitℤ· K (pos 5)
          where
          orders : (a : fst Y) → pos 24 ℤ[ K ]· fst (P.With.At.by v F.fib) a ≡ K.1g
          orders = S.elim (λ _ → S.isSetPathImplicit) λ u →
            send {n = 24} (π'∘∙Hom 16 u) S.∣ suspMap 15 v ∣₂ (TenthOddCriterion.period _)

        primary : (v : π' 16 (S₊∙ 6)) → Good (fst up v)
        primary = S.elim (λ _ → isProp→isSet T.squash₁) λ v →
          let u = S.∣ idfun∙ (S₊∙ 9) ∣₂
              b = P.With.At.by v (S₊∙ 4)
              l = compGroupHom b f
          in T.rec T.squash₁ (λ { (a , z , r) → T.map
            (λ { (k , path) → pos 15 ℤ[ A ]· fst b a ,
                (homPresℤ· f (fst b a) (pos 15) ∙ cong (pos 15 ℤ[ C ]·_)
                  (cong (fst l) (sym path) ∙ homPresℤ· l W.square k
                    ∙ cong (k ℤ[ C ]·_) (square v) ∙ rUnitℤ· C k) ∙ rUnitℤ· C (pos 15)) ,
                (homPresℤ· include (fst b a) (pos 15) ∙ cong (fst scale) (P.With.commute v j a)
                  ∙ r ∙ cong (fst scale) (sym (B.natural v u)
                  ∙ cong (fst d) (cong S.∣_∣₂ (∘∙-idˡ (suspMap 17 (suspMap 16 (suspMap 15 v))))))) })
            (W.kernel→multiple a (compare a ∙ cong (fst X.up) z ∙ pres1 (snd X.up))) })
            (Along.At.relative j 5 (Chart.period 1 _ (second-stem 0)) V.halves₆ 8 roots
              (compGroupHom (P.With.At.by v F.fib) scale) (period v) g onto
              (fst (B.δ 6) u) (B.zero 6 u))

        exceptional : Good s₉
        exceptional = let v = ν 8
                          u = S.∣ StableStems.SeventhRange.projection 0 ∣₂
                          b = P.With.At.by v F.fib
                          z = fst (B.δ 13) u
          in T.map (λ { (a , t) → fst (P.With.At.by v (S₊∙ 4)) a , product a ,
            P.With.commute v j a ∙ cong (fst b) (t ∙ cong (pos 15 ℤ[ π'Gr 13 F.fib ]·_)
              (cong (fst (B.δ 13)) (seventh-stem-at-one 0)))
            ∙ homPresℤ· b z (pos 15) ∙ cong (fst scale) (sym (B.natural v u)
              ∙ cong (fst d) (sym at-nine)) }) (EtaOddLift.On.lift₁₅ h p)
        sum : (x y : fst (Ten 9)) → Good x → Good y → Good (GroupStr._·_ (snd (Ten 9)) x y)
        sum x y = T.rec2 T.squash₁ (λ { (a , s , r) (b , t , u) →
          T.∣ a A.· b , (pres· (snd f) a b ∙ cong₂ C._·_ s t ∙ C.·IdR _) ,
            (pres· (snd include) a b ∙ cong₂ K._·_ r u ∙ sym (pres· (snd δ) x y)) ∣₁ })


        multiples : (n : ℕ) (x : fst (Ten 9)) → Good x → Good (pos n ℤ[ Ten 9 ]· x)
        multiples n x = T.map (λ { (a , z , r) → pos n ℤ[ A ]· a ,
          (homPresℤ· f a (pos n) ∙ cong (pos n ℤ[ C ]·_) z ∙ rUnitℤ· C (pos n)) ,
          (homPresℤ· include a (pos n) ∙ cong (pos n ℤ[ K ]·_) r
            ∙ sym (homPresℤ· δ x (pos n))) })

        from-seven : (x : fst (Ten 7)) → Good (fst Tenth.double x)
        from-seven x = T.rec T.squash₁ (λ { (v , t) →
          subst Good (cong (fst Tenth.double) t) (primary v) }) (onto-six x)

        both : (x : fst (Ten 9)) → Good x
        both x = T.rec T.squash₁ (λ c → subst Good (secEq (fst (Charts.With.nine c)) x)
          (all c (invEq (fst (Charts.With.nine c)) x))) M.exists
          where
          all : (c : M.Candidate) (z : fst Charts.P) → Good (fst (fst (Charts.With.nine c)) z)
          all c (i , y) = let r = fst (fst (Charts.With.seven c)) ((0 , tt) , y)
                              t = GroupStr.·IdL (snd (Ten 7))
            in sum _ _ (multiples (fst i) _ (multiples 3 s₉ exceptional))
              (subst Good (cong (fst Tenth.double) (t _)) (from-seven r))

        compare-large : (x : fst A) → fst E x ≡ fst R.up (fst (F.fib→A 16) (fst include x))
        compare-large = S.elim (λ _ → S.isSetPathImplicit) λ u →
          cong S.∣_∣₂ (bot□ {A = S₊∙ 4} 16 u)
          ∙ cong (fst R.up) (cong S.∣_∣₂ (→∙Homogeneous≡ (isHomogeneousPath _ _) refl))

        acyclic : Mod 2 G.fib 17
        acyclic Z two = fibre (fst j) (isConnectedSubtr 3 2 (FiveFibreCore.Outer.connected h)) Z 17
          (isEquiv→isEmbedding (Restr.restriction (fst h) refl (fst j) (λ _ → refl) Z 18
            (JamesEighteen.Through.embedding (fst h) Z (FiveColumns.On.eight h p Z two)
              (FiveColumns.On.twelve h p Z two) (JamesSixteen.On.sixteen h p Z two)))) (pt F.fib)


    abstract
      divide : (x : fst A) → isInKer include x →
        T.∥ Σ[ y ∈ fst A ] isInKer include y × (pos 2 ℤ[ A ]· y ≡ x) ∥₁
      divide x r = T.rec T.squash₁ (λ { (v , t) → T.map
        (λ { (u , w) → fst (G.fib→A 16) u , G.Im-fib→A⊂Ker-A→B 16 _ T.∣ u , refl ∣₁ ,
          sym (homPresℤ· (G.fib→A 16) u (pos 2)) ∙ cong (fst (G.fib→A 16)) w ∙ t })
          (Detection.For.halves G.fib (isConnectedSubtr 4 3 (FiveFibre.On.connected h p)) 14 acyclic v) })
          (G.Ker-A→B⊂Im-fib→A 16 x r)

      boundary : (x : fst A) → isInKer E x → isInIm d (fst include x)
      boundary x e = B.exact 16 (fst include x)
        (isoFunInjective (fst R.adj) _ _ (sym (compare-large x) ∙ e ∙ sym (pres1 (snd R.up))))

      forget : (x : fst A) → isInKer include x → isInKer f x
      forget x u = T.rec (C.is-set _ _) (λ { (y , _ , r) →
          cong (fst f) (sym r) ∙ two y }) (divide x u)


      kills : (x : fst A) → isInKer E x → isInKer f x
      kills x e = T.rec (C.is-set _ _) (λ { (z , r) → T.rec (C.is-set _ _) (λ { (y , s , q) →
        let u = pos 15 ℤ[ A ]· x in
        sym (snd (inverse 2 15 1 7 refl) C (fst f x)
          (sym (homPresℤ· f x (pos 2)) ∙ two x))
          ∙ C.·IdR _ ∙ sym (homPresℤ· f x (pos 15))
          ∙ sym (C.·IdR _)
          ∙ sym (cong (fst f u C.·_) (presinv (snd f) y
              ∙ cong C.inv s ∙ GroupTheory.inv1g C))
          ∙ sym (pres· (snd f) u (A.inv y))
          ∙ forget _ (pres· (snd include) u (A.inv y)
              ∙ cong₂ K._·_ (homPresℤ· include x (pos 15)
                ∙ cong (fst scale) (sym r) ∙ sym q) (presinv (snd include) y) ∙ K.·InvR _) })
        (both z) }) (boundary x e)
