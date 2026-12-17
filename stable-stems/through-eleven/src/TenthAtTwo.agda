{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module TenthAtTwo where

private
  module NinthPowerImage where
    -- Multiplication by nine preserves the 2-primary subgroup and kills
    -- the odd contribution. In the James fibre this eliminates the
    -- divisible coordinate before the two cosets are counted.
    open import Cubical.Foundations.Prelude hiding (lower)
    open import Cubical.Foundations.Pointed.Homogeneous using (isHomogeneousPath; →∙Homogeneous≡)
    open import Cubical.Foundations.Isomorphism using (Iso)
    open import Cubical.Data.Int.Base using (pos)
    open import Cubical.Data.Fin.Base using (Fin)
    open import Cubical.Data.Sigma using (_×_)
    open import Cubical.HITs.Sn.Base using (S₊∙)
    import Cubical.HITs.PropositionalTruncation as T
    import Cubical.HITs.SetTruncation as S
    open import Cubical.Homotopy.Group.Base using (π'-comm; 1π')
    open import Cubical.Homotopy.Group.LES using (module π'LES)
    open import Cubical.Homotopy.Group.SuspensionMap using (bot□)
    open import Cubical.Algebra.Group.Base using (GroupStr)
    open import Cubical.Algebra.Group.Morphisms using (IsGroupHom)
    open import Cubical.Algebra.Group.MorphismProperties using (compGroupHom)
    open import Cubical.Algebra.Group.ZAction using (_ℤ[_]·_; homPresℤ·; rUnitℤ·)
    open import StemThree.FiniteFamilyBound using (ImageBound; isPropImageBound; image-via; precompose-surjection; source-bound)
    open import StemThree.BoundTransfers using (fin-bound)
    open import StemThree.GroupImageBound using (extension-from-lift)
    open import StemThree.TwoPrimaryReadout using (multiply)
    open import StemSeven.TorsionTransfer using (module Torsion)
    open import SevenFibreHopf using (module Adj)
    import FiveFibre
    import FiveJames
    import FiveComparison
    import DivisibleImage
    import TenthSuspensions as E
    open import OctonionicSquare using (module Tenth)
    open import TenthDescent using (to-seven; onto-seven; to-nine)
    open import TenthImage using (E₄; times-four; module With)
    open import TenthStem using (module Proved)
    import NineSquareEta as N

    private
      open IsGroupHom
      module A = Adj (S₊∙ 4) 13
      module V = GroupStr (snd (E.A 9))
      scale = Torsion.scale (E.A 9) (π'-comm 17 {A = S₊∙ 9}) 9
      out = compGroupHom to-nine scale
      output = compGroupHom A.up out
      twice-suspended = compGroupHom Tenth.double scale

      abstract
        kill : (x : fst (E.A 9)) → pos 8 ℤ[ E.A 9 ]· fst scale x ≡ 1π' 19
        kill x = sym (multiply (E.A 9) x 8 9) ∙ multiply (E.A 9) x 3 24
          ∙ cong (pos 3 ℤ[ E.A 9 ]·_) (Proved.period x) ∙ rUnitℤ· (E.A 9) (pos 3)

      module Fibre (h : FiveFibre.James) (p : FiveFibre.Agreement h) where
        module J = FiveFibre.On h p
        module C = FiveComparison.On h p
        module F = π'LES h
        module G = π'LES J.j
        d = G.B→fib 12
        i = G.A→B 13
        j = F.fib→A 13
        read = compGroupHom j output
        module Q = DivisibleImage.Exact i d (G.Ker-B→fib⊂Im-A→B 12)
          (With.boundary-onto h p) (J.halves C.comparison)

        abstract
          triangle : (a : fst (E.A 4)) → fst E₄ a ≡ fst A.up (fst j (fst i a))
          triangle = S.elim (λ _ → S.isSetPathImplicit) λ u →
            cong S.∣_∣₂ (bot□ {A = S₊∙ 4} 13 u)
            ∙ cong (fst A.up) (cong S.∣_∣₂ (→∙Homogeneous≡ (isHomogeneousPath _ _) refl))

          lower : ImageBound 4 (fst read)
          lower = image-via (fst read) (times-four 9) (λ x → T.map
            (λ { (a , y , e) → a , cong (fst out) (triangle a)
              ∙ sym (V.·IdR _) ∙ cong (fst read (fst i a) V.·_)
                (sym (homPresℤ· read y (pos 8) ∙ kill (fst to-nine (fst A.up (fst j y)))))
              ∙ sym (pres· (snd read) (fst i a) _) ∙ cong (fst read) e })
            (Q.At.decompose 3 x)) Proved.even

          bound : ImageBound 8 (fst out)
          bound = precompose-surjection (fst out) (fst A.up)
            (λ x → T.∣ Iso.inv (fst A.adj) x , Iso.sec (fst A.adj) x ∣₁)
            (extension-from-lift output (F.A→B 13) (fst j) (With.two h p)
              (F.Ker-A→B⊂Im-fib→A 13) lower)

      side : Fin 2 → fst (E.A 9)
      side i = fst scale (N.Cosets.side i)
      both : Fin 2 × fst (E.A 7) → fst (E.A 9)
      both (i , v) = side i V.· fst twice-suspended v

    abstract
      double : ImageBound 8 (fst twice-suspended)
      double = precompose-surjection (fst twice-suspended) (fst to-seven) onto-seven
        (T.rec (isPropImageBound 8 (fst out)) (λ { (h , p) → Fibre.bound h p }) FiveJames.extension)

      nine : ImageBound 16 (λ x → pos 9 ℤ[ E.A 9 ]· x)
      nine = image-via (fst scale) both (λ y → T.rec T.squash₁
        (λ { ((i , x , p) , e) → T.map (λ { (v , q) → (i , v) ,
          cong (side i V.·_) (cong (fst scale) q)
          ∙ sym (pres· (snd scale) (N.Cosets.side i) x) ∙ cong (fst scale) e }) p })
        (N.covers y))
        (DivisibleImage.join side (fst twice-suspended) V._·_ (source-bound side (fin-bound 2)) double)

private
  module Primary24 where
    -- For exponent dividing 24, multiplication by 9 projects onto the
    -- subgroup killed by 8. This lets one halve bounds on that subgroup
    -- through surjections with a specified nonzero involution in the kernel.
    open import Cubical.Foundations.Prelude
    open import Cubical.Data.Nat.Base using (ℕ; _·_)
    open import Cubical.Data.Int.Base using (pos)
    open import Cubical.Data.Unit using (tt)
    open import Cubical.Relation.Nullary using (¬_)
    import Cubical.Data.Empty as Empty
    import Cubical.HITs.PropositionalTruncation as T
    open import Cubical.Algebra.Group.Base using (Group₀; GroupStr)
    open import Cubical.Algebra.Group.Subgroup using (kerGroup≡)
    open import Cubical.Algebra.Group.Morphisms using
      (GroupHom; GroupEquiv; IsGroupHom; isInKer; isSurjective; isInjective)
    open import Cubical.Algebra.Group.MorphismProperties using (isInjective→isMono)
    open import Cubical.Algebra.Group.Instances.IntMod using (ℤGroup/_; ℤ/2-elim)
    open import Cubical.Algebra.Group.ZAction using (_ℤ[_]·_; homPresℤ·; rUnitℤ·)
    open import StemSeven.TorsionTransfer using (Comm; module Torsion; module At)
    open import StemThree.FiniteFamilyBound using (Bound; ImageBound)
    open import StemThree.TwoPrimaryReadout using (multiply)
    open import StemThree.BoundExhaustion using (finite-equivalence)
    open import StemThree.CyclicPower using (module Generated)
    import CyclicKernel

    Period : Group₀ → Type₀
    Period G = (x : fst G) → pos 24 ℤ[ G ]· x ≡ GroupStr.1g (snd G)

    module On (G : Group₀) (c : Comm G) where
      module X = Torsion G c 8
      private module U = GroupStr (snd G)
      times-nine : fst G → fst G
      times-nine x = pos 9 ℤ[ G ]· x

      abstract
        fixes : (x : fst X.group) → times-nine (fst x) ≡ fst x
        fixes (x , p) = cong (x U.·_) p ∙ U.·IdR x

        projects : Period G → (x : fst G) → isInKer X.scale (times-nine x)
        projects e x = sym (multiply G x 8 9) ∙ multiply G x 3 24
          ∙ cong (pos 3 ℤ[ G ]·_) (e x) ∙ rUnitℤ· G (pos 3)

        subgroup : {k : ℕ} → ImageBound k times-nine → Bound k (fst X.group)
        subgroup small l f = T.map (λ { (c , p) → c , λ i j r →
          kerGroup≡ X.scale (sym (fixes (f i)) ∙ p i j r ∙ fixes (f j)) })
          (small l (λ i → fst (f i)))

        image : {k : ℕ} → Period G → Bound k (fst X.group) → ImageBound k times-nine
        image e small l f = T.map (λ { (c , p) → c , λ i j r → cong fst (p i j r) })
          (small l (λ i → times-nine (f i) , projects e (f i)))

        binary : (x : fst G) → pos 2 ℤ[ G ]· x ≡ U.1g → isInKer X.scale x
        binary x p = multiply G x 4 2 ∙ cong (pos 4 ℤ[ G ]·_) p ∙ rUnitℤ· G (pos 4)

      module Marked (x : fst G) (two : pos 2 ℤ[ G ]· x ≡ U.1g) (nz : ¬ (x ≡ U.1g)) where
        point : fst X.group
        point = x , binary x two
        private
          module P = Generated X.group point 1 (kerGroup≡ X.scale two)

          abstract
            injective : isInjective P.hom
            injective = ℤ/2-elim {A = λ i → isInKer P.hom i → i ≡ (0 , tt)}
              (λ _ → refl) (λ q → Empty.rec (nz (sym (U.·IdR x) ∙ cong fst q)))

        chart : Bound 2 (fst X.group) → GroupEquiv (ℤGroup/ 2) X.group
        chart small = (P.map , finite-equivalence (GroupStr.is-set (snd X.group))
          small P.map (isInjective→isMono P.hom injective)) , snd P.hom

        mark : (small : Bound 2 (fst X.group)) → fst (fst (fst (chart small)) (1 , tt)) ≡ x
        mark small = U.·IdR x

    module Along {G H : Group₀} (c : Comm G) (d : Comm H) (f : GroupHom G H)
      (onto : isSurjective f) (e : Period G) where
      private
        module A = On G c
        module B = On H d
        module R = At c d f 8
        module U = GroupStr (snd G)
        module V = GroupStr (snd H)

      abstract
        period : Period H
        period y = T.rec (V.is-set _ _) (λ { (x , p) → cong (pos 24 ℤ[ H ]·_) (sym p)
          ∙ sym (homPresℤ· f x (pos 24)) ∙ cong (fst f) (e x) ∙ IsGroupHom.pres1 (snd f) }) (onto y)

        surjective : isSurjective R.restriction
        surjective y = T.map (λ { (x , p) → (A.times-nine x , A.projects e x) ,
          kerGroup≡ B.X.scale (homPresℤ· f x (pos 9) ∙ cong B.times-nine p ∙ B.fixes y) }) (onto (fst y))

        halve : (x : fst G) → pos 2 ℤ[ G ]· x ≡ U.1g → isInKer f x → ¬ (x ≡ U.1g) →
          (k : ℕ) → Bound (k · 2) (fst A.X.group) → Bound k (fst B.X.group)
        halve x p q nz = CyclicKernel.halve R.restriction surjective
          (x , A.binary x p) (kerGroup≡ B.X.scale q) (λ z → nz (cong fst z))

-- The 2-primary part of the tenth stem. The three nonzero Whitehead
-- classes reduce the bound 16 at S⁹ to 2 at S¹², where μη survives.
open import Cubical.Foundations.Prelude
open import Cubical.Data.Nat.Base using (ℕ; _+_)
open import Cubical.Data.Int.Base using (pos)
open import Cubical.Data.Unit using (tt)
open import Cubical.HITs.Sn.Base using (S₊∙)
open import Cubical.Homotopy.Group.Base using (π'-comm)
open import Cubical.Algebra.Group.Base using (Group₀)
open import Cubical.Algebra.Group.Instances.IntMod using (ℤGroup/_)
open import Cubical.Algebra.Group.Morphisms using (GroupEquiv)
open import Cubical.Algebra.Group.ZAction using (_ℤ[_]·_)
open import StemSeven.TorsionTransfer using (Comm; module Torsion)
import StemSeven.Signs as Signs
open import StemThree.FiniteFamilyBound using (Bound; ImageBound)
open import TenthSuspensions using (A; E₉; E₁₀; E₁₁; onto-nine; onto-ten; onto-eleven; module Eleven)
open import TenthKernels using (module K₉; module K₁₀)
open import TenthMarks using (μη; two)
open import TenthDetection using (mu-eta; module Whitehead)
open import TenthStem using (module Proved)
open Primary24 using (Period; module On; module Along)

private
  abelian : (n : ℕ) → Comm (A n)
  abelian n = π'-comm (8 + n) {A = S₊∙ n}

primary : ℕ → Group₀
primary n = Torsion.group (A n) (abelian n) 8

private
  module N = Along (abelian 9) (abelian 10) E₉ onto-nine Proved.period
  module T = Along (abelian 10) (abelian 11) E₁₀ onto-ten N.period
  module L = Along (abelian 11) (abelian 12) E₁₁ onto-eleven T.period
  module Stable = On (A 12) (abelian 12)
  module Marked = Stable.Marked μη two mu-eta

abstract
  period-ten : Period (A 10)
  period-ten = N.period
  period-eleven : Period (A 11)
  period-eleven = T.period
  period : Period (A 12)
  period = L.period

  nine : Bound 16 (fst (primary 9))
  nine = On.subgroup (A 9) (abelian 9) NinthPowerImage.nine

  ten : Bound 8 (fst (primary 10))
  ten = N.halve K₉.u K₉.period (K₉.killed K₉.C.generator) Whitehead.nine-nonzero 8 nine

  eleven : Bound 4 (fst (primary 11))
  eleven = T.halve K₁₀.u K₁₀.period (K₁₀.killed K₁₀.C.generator) Whitehead.ten-nonzero 4 ten

  twelve : Bound 2 (fst (primary 12))
  twelve = L.halve Eleven.square (Signs.At.double (A 11) Eleven.square ∙ Eleven.twice)
    Eleven.square-suspends-to-zero Eleven.nonzero 2 eleven

  image : ImageBound 2 (λ x → pos 9 ℤ[ A 12 ]· x)
  image = Stable.image period twelve

  chart : GroupEquiv (ℤGroup/ 2) (primary 12)
  chart = Marked.chart twelve

  mark : fst (fst (fst chart) (1 , tt)) ≡ μη
  mark = Marked.mark twelve
