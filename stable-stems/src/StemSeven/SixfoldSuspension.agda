{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module StemSeven.SixfoldSuspension where

private
  module TripledQuotient where
    -- After tripling, the bottom residual term needs only two labels.
    -- The two intermediate suspensions and parity each contribute two.
    open import Cubical.Foundations.Prelude
    open import Cubical.Foundations.Function using (_∘_)
    open import Cubical.Data.Int.Base using (pos)
    open import Cubical.Data.Fin.Base using (fzero)
    open import Cubical.HITs.Sn.Base using (S₊∙)
    import Cubical.HITs.PropositionalTruncation as T
    import Cubical.HITs.SetQuotients as SQ
    open import Cubical.Homotopy.Group.Base using (π'; π'-comm)
    open import Cubical.Algebra.Group.Base using (GroupStr)
    open import Cubical.Algebra.Group.Morphisms
    open import Cubical.Algebra.Group.MorphismProperties using (compGroupHom)
    open import Cubical.Algebra.Group.ZAction using (_ℤ[_]·_; homPresℤ·)
    open import Cubical.Algebra.Group.Exact using (ker∈im)
    open import StemThree.FiniteFamilyBound using (ImageBound; image-via; precompose-surjection)
    open import StemThree.GroupImageBound using (extension-from-lift; extension)
    open import StemSeven.Projection using (G; D₇; Projection; SphereFibre)
    open import StemSeven.SixKernel using (E; first)
    open import StemSeven.SixBound public using (module C)
    open import StemSeven.TripleTop using (Triples)
    open import StemSeven.TripleEight using (triple)
    open import StemSeven.SixCosets using (tripled)
    open import StemSeven.OddKernel using (Source)
    import StemSeven.JamesDescent as J
    import StemSeven.JamesBound as B
    import StemSeven.JamesResidual as R
    import StemSeven.Parity as P

    private
      module Q = GroupStr (snd C.Q)
      parity : ImageBound 2 (fst P.χ)
      parity l f = T.∣ fst P.χ ∘ f , (λ _ _ p → p) ∣₁

      -- Precombining tripling with each homomorphism avoids choosing a
      -- commutativity witness for the quotient groups.
      three = compGroupHom (triple G (π'-comm 14 {A = S₊∙ 9})) C.project
      residual = compGroupHom (triple Source (π'-comm 10 {A = S₊∙ 5})) R.residual
      high = compGroupHom P.double three
      mid = compGroupHom J.double high

      abstract
        low : (a : π' 8 (S₊∙ 5)) → Triples a → ImageBound 2 (fst residual)
        low a cover = image-via (fst residual) (λ u → pos 3 ℤ[ R.C.Q ]· fst R.residual u)
          (λ u → T.∣ u , sym (homPresℤ· R.residual u (pos 3)) ∣₁) (tripled a cover)

        -- A zero tripled residual puts the threefold multiple of J.double u
        -- in the image of R.triple. Lifting once more through first makes
        -- its double suspension a sixfold suspension.
        vanish : isSurjective first → (u : fst Source) → isInKer residual u → isInKer mid u
        vanish susp u p = C.kills _ (T.rec T.squash₁ (λ { (v , eq) →
          T.map (λ { (w , over) → w , cong (fst P.double)
            (cong (fst R.triple) over ∙ eq ∙ homPresℤ· J.double u (pos 3))
              ∙ homPresℤ· P.double (fst J.double u) (pos 3) }) (susp v) })
          (R.C.kernel (fst J.double (pos 3 ℤ[ Source ]· u)) p))

        middle : isSurjective first → (a : π' 8 (S₊∙ 5)) → Triples a → ImageBound 2 (fst mid)
        middle susp a cover = extension mid residual {m = 2} {n = 1} (low a cover) (λ l f →
          T.∣ (λ _ → fzero) , (λ i j _ → vanish susp (fst (f i)) (snd (f i))
            ∙ sym (vanish susp (fst (f j)) (snd (f j)))) ∣₁)

        upper : isSurjective first → (h : Projection) → SphereFibre h
          → (a : π' 8 (S₊∙ 5)) → Triples a → ImageBound 16 (fst three)
        upper susp h s a cover =
          extension-from-lift three P.χ (fst P.double) parity (λ g → ker∈im (P.On.exact h s g))
            (J.ToSeven.image high (J.ToSix.image (compGroupHom B.Six.suspension high)
              (middle susp a cover)))

    abstract
      bound : isSurjective first → (h : Projection) → SphereFibre h
        → (a : π' 8 (S₊∙ 5)) → Triples a →
          ImageBound 16 (λ g → pos 3 ℤ[ C.Q ]· fst C.project g)
      bound susp h s a cover = image-via (λ g → pos 3 ℤ[ C.Q ]· fst C.project g) (fst three)
        (λ g → T.∣ g , homPresℤ· C.project g (pos 3) ∣₁) (upper susp h s a cover)

      quotient : isSurjective first → (h : Projection) → SphereFibre h
        → (a : π' 8 (S₊∙ 5)) → Triples a → ImageBound 16 (pos 3 ℤ[ C.Q ]·_)
      quotient susp h s a cover = precompose-surjection (pos 3 ℤ[ C.Q ]·_) (fst C.project)
        SQ.[]surjective (bound susp h s a cover)

private
  module ThreeQuotient where
    -- Sixteen times every stem class can be read on the kernel of the
    -- second James-stage projection. The relative coordinate there has
    -- only three values after passage to the quotient by six suspensions.
    open import Cubical.Foundations.Prelude
    open import Cubical.Foundations.Function using (_∘_)
    open import Cubical.Foundations.Pointed
    open import Cubical.Foundations.GroupoidLaws using (cong-∙; rUnit)
    open import Cubical.Data.Int using (pos)
    open import Cubical.Data.Nat using (ℕ; _·_)
    open import Cubical.HITs.Sn using (S₊∙; ptSn)
    open import Cubical.HITs.Susp using (north; south; merid)
    import Cubical.HITs.PropositionalTruncation as PT
    import Cubical.HITs.SetTruncation as ST
    open import Cubical.Homotopy.Group.Base
    open import Cubical.Homotopy.Group.SuspensionMap using (botᵣ)
    open import Cubical.Algebra.Group.Base using (Group₀; GroupStr)
    open import Cubical.Algebra.Group.Morphisms
    open import Cubical.Algebra.Group.MorphismProperties using (compGroupHom)
    open import Cubical.Algebra.Group.Properties using (module GroupTheory)
    open import Cubical.Algebra.Group.ZAction using (_ℤ[_]·_; homPresℤ·)
    open import StemThree.FiniteFamilyBound using (ImageBound; image-via)
    open import StemThree.GroupImageBound using (kernel-read)
    open import StemThree.TwoPrimaryReadout using (multiply)
    open import StemSeven.Projection using (G; D₇; Projection; SphereFibre)
    open import StemSeven.OddKernel using (Source)
    open import StemSeven.JamesTop using (module J₂; module Real; collapse; projection; image; Reversal)
    open J₂ using (stage; read)
    open import StemSeven.JamesReversal using (reversal)
    open import StemSeven.SixKernel using (first)
    open import StemSeven.SixBound using (module C)
    import StemSeven.JamesResidual as R
    import StemSeven.JamesDescent as J
    import StemSeven.JamesCyclicImage as Cyclic
    import StemSeven.Parity as P
    import StemSeven.ThreeCosets as Lower

    readout : fst G → fst C.Q
    readout g = pos 16 ℤ[ C.Q ]· fst C.project g

    private
      open IsGroupHom
      module T = GroupStr (snd Source)
      module U = GroupStr (snd (π'Gr 10 stage))
      module V = GroupStr (snd (π'Gr 10 (S₊∙ 8)))
      module S = GroupTheory Source

      module Flip (r : stage →∙ stage) (top : collapse ∘∙ r ≡ collapse)
        (letters : (u : fst stage) → fst read (fst r u) ≡ sym (fst read u)) where
        tr = π'∘∙Hom 10 r
        private
          adj : (S₊∙ 11 →∙ stage) → S₊∙ 12 →∙ S₊∙ 5
          adj f = botᵣ {A = S₊∙ 4} 11 (read ∘∙ f)

          inverse : (f : S₊∙ 11 →∙ stage) → adj (r ∘∙ f) ≡ -Π (adj f)
          inverse f k .fst north = north
          inverse f k .fst south = north
          inverse f k .fst (merid a i) = (letters (fst f a) ∙ cong sym (sym
            (cong-∙ (fst (adj f)) (merid a) (sym (merid (ptSn 11)))
              ∙ cong (fst read (fst f a) ∙_) (cong sym (snd (read ∘∙ f)))
              ∙ sym (rUnit _)))) k i
          inverse f k .snd = refl

        abstract
          plus : (x : π' 11 stage) → fst projection (fst tr x) ≡ fst projection x
          plus = ST.elim (λ _ → ST.isSetPathImplicit) λ f → cong ST.∣_∣₂
            (sym (∘∙-assoc collapse r f) ∙ cong (_∘∙ f) top)

          minus : (x : π' 11 stage) → fst Real.realize (fst tr x) ≡ T.inv (fst Real.realize x)
          minus = ST.elim (λ _ → ST.isSetPathImplicit) λ f → cong ST.∣_∣₂ (inverse f)

      letters : Ker projection → fst Source
      letters y = fst Real.realize (fst y)

      -- Subtracting the reversal leaves zero top projection and doubles
      -- the realization before any quotient has been taken.
      difference : Reversal → (x : π' 11 stage) →
        Σ[ y ∈ Ker projection ] letters y ≡ pos 2 ℤ[ Source ]· fst Real.realize x
      difference (r , top , lin) x = (y , proj) , eq
        where
        module D = Flip r top lin
        y = x U.· U.inv (fst D.tr x)
        proj : isInKer projection y
        proj = pres· (snd projection) x (U.inv (fst D.tr x))
          ∙ cong (fst projection x V.·_) (presinv (snd projection) (fst D.tr x)
            ∙ cong V.inv (D.plus x)) ∙ V.·InvR _
        z = fst Real.realize x
        eq : fst Real.realize y ≡ pos 2 ℤ[ Source ]· z
        eq = pres· (snd Real.realize) x (U.inv (fst D.tr x))
          ∙ cong (z T.·_) (presinv (snd Real.realize) (fst D.tr x)
            ∙ cong T.inv (D.minus x) ∙ S.invInv z ∙ sym (T.·IdR z))

      abstract
        twice : (u : fst Source) → PT.∥ Σ[ y ∈ Ker projection ] letters y ≡ pos 2 ℤ[ Source ]· u ∥₁
        twice u = PT.map2 (λ rev → λ { (x , eq) → fst (difference rev x) ,
          snd (difference rev x) ∙ cong (pos 2 ℤ[ Source ]·_) eq }) reversal (Real.onto (0 , refl) u)

      module Compose {X : Type₀} {A B : Group₀} (u : X → fst A) (v : GroupHom A B)
        (m n : ℕ) (before : (a : fst A) → PT.∥ Σ[ x ∈ X ] u x ≡ pos m ℤ[ A ]· a ∥₁)
        (after : (b : fst B) → isInIm v (pos n ℤ[ B ]· b)) where
        combine : (b : fst B) → PT.∥ Σ[ x ∈ X ] fst v (u x) ≡ pos (m · n) ℤ[ B ]· b ∥₁
        combine b = PT.rec PT.squash₁ (λ { (a , p) → PT.map (λ { (x , q) →
          x , cong (fst v) q ∙ homPresℤ· v a (pos m)
            ∙ cong (pos m ℤ[ B ]·_) p ∙ sym (multiply B b m n) }) (before a) }) (after b)

      middle : Ker projection → fst D₇
      middle = fst J.double ∘ letters
      high : GroupHom D₇ C.Q
      high = compGroupHom P.double C.project

      abstract
        eight : (a : fst D₇) → PT.∥ Σ[ y ∈ Ker projection ] middle y ≡ pos 8 ℤ[ D₇ ]· a ∥₁
        eight = Compose.combine letters J.double 2 4 twice J.descend

        kernel : isSurjective first → (a : fst D₇) → isInKer R.C.project a → isInKer high a
        kernel susp a p = C.kills _ (PT.rec PT.squash₁ (λ { (b , eq) → PT.map
          (λ { (x , e) → x , cong (fst P.double) (cong (fst R.triple) e ∙ eq) })
            (susp b) }) (R.C.kernel a p))

        via : isSurjective first → ImageBound 3 (fst high ∘ middle)
        via susp l f = PT.map (λ { (label , control) → label , λ i j eq →
          Cyclic.Argument.transfer R.C.project high (kernel susp)
            (middle (f i)) (middle (f j)) (control i j eq) }) (Lower.three l f)

        sixteen : (h : Projection) → SphereFibre h → (g : fst G) →
          PT.∥ Σ[ y ∈ Ker projection ] fst high (middle y) ≡ readout g ∥₁
        sixteen h t g = PT.map (λ { (y , eq) → y , cong (fst C.project) eq
          ∙ homPresℤ· C.project g (pos 16) })
          (Compose.combine middle P.double 8 2 eight (P.On.doubles h t) g)

    abstract
      three : (susp : isSurjective first) (h : Projection) (t : SphereFibre h) → ImageBound 3 readout
      three susp h t = image-via readout (fst high ∘ middle) (sixteen h t) (via susp)

-- Six suspensions E : π₁₀(S³) → π₁₆(S⁹). We isolate the contribution
-- of the James boundary at 3, and the part independent of that boundary.
open import Cubical.Foundations.Prelude hiding (lower)
open import Cubical.Foundations.Equiv using (_≃_)
open import Cubical.Data.Nat using (ℕ; suc; _·_)
open import Cubical.Data.Int using (pos)
open import Cubical.Data.Unit using (tt)
open import Cubical.HITs.Sn using (S₊∙)
import Cubical.HITs.PropositionalTruncation as T
import Cubical.HITs.SetQuotients as SQ
open import Cubical.Algebra.Group.Morphisms using (GroupEquiv; isInjective)
open import Cubical.Algebra.Group.Instances.IntMod using (ℤGroup/_)
open import Cubical.Algebra.Group.ZAction using (_ℤ[_]·_)
open import StemThree.FiniteFamilyBound using (Bound; ImageBound; precompose-surjection; source-bound)
open import StemThree.BoundTransfers using (group-equiv-bound)
open import StemSeven.BoundsFromThreeSphere public
import StemSeven.BoundsFromThreeSphere as Six
open import StemSeven.FourthStem using (q; chart; two-cosets)
open import StemSeven.ThirdPrimary using (a; covers)
open import StemSeven.FromThree public using (S)
open import StemSeven.TwoKernel public using (first; two; three; four; E)
open import StemSeven.SixBound public using (module C)
open import StemSeven.SixOdd public using (module Low; module High)
open import StemSeven.StableTorsion public using (module Stable)
open import StemSeven.BoundaryCriterion public using (NoThree; Descent; Killed; Multiple)
open import StemSeven.SixteenQuotient public using (Exponent; exponent)
import StemSeven.TripleBottom as B
import StemSeven.SixCosets as Residue
import StemSeven.SixBound as BoundE
import StemSeven.TwoKernel as Kernel
import StemSeven.SixOdd as OddE
import StemSeven.StableTorsion as Spectra
import StemSeven.BoundaryCriterion as Boundary
import StemSeven.SixteenQuotient as Quotient

import StemSeven.TwoPart as Primary

open Kernel.Lower q chart fourth-stem eta-onto public using (first-equivalence;
  first-onto; first-injective; two-injective; third-injective; three-injective)

ImageSmall = ImageBound 15 (fst E)

module Calculation (h : Projection) (s : SphereFibre h) where
  open Six.On h s public
  private
    module Limits = BoundE.On first-onto h s
    module General = Limits.With (Residue.six a covers)
    module X = Boundary.On q chart fourth-stem h s
    module Y = OddE.On q chart fourth-stem h s
  open Kernel.On q chart fourth-stem eta-onto h s public using (kernel) renaming (small to kernel-bound)
  open X public using (times-48; killed-48; required; from-stable)
  open X.With two-cosets public using (descent-iff; torsion-iff)
  open Y public using (injective; away)

  abstract
    quotient-48 : Bound 48 (fst C.Q)
    quotient-48 = General.quotient

    quotient-16 : Nonzero → Bound 16 (fst C.Q)
    quotient-16 nz = Limits.With.quotient (two-cosets nz)

    times-16 : Nonzero → Descent
    times-16 nz = X.times-16 (two-cosets nz)

    at-two : ImageBound 16 (pos 3 ℤ[ C.Q ]·_)
    at-two = TripledQuotient.quotient first-onto h s a covers

    at-three : ImageBound 3 (pos 16 ℤ[ C.Q ]·_)
    at-three = precompose-surjection (pos 16 ℤ[ C.Q ]·_) (fst C.project)
      SQ.[]surjective (ThreeQuotient.three first-onto h s)

    upper-720 : ImageSmall → Bound 720 (fst K)
    upper-720 b = group-equiv-bound bridge (General.total b)

    small-720 : Small → Bound 720 (fst K)
    small-720 b = upper-720 (source-bound (fst E) b)

    upper-240 : ImageSmall → Nonzero → Size
    upper-240 b n = Limits.With.total (two-cosets n) b

    from-image : ImageSmall → OddThree → Nonzero → StableStem
    from-image b o n = abstract-group (upper-240 b n) (odd-survives o)

    image-iff : ImageSmall → OddThree → T.∥ StableStem ∥₁ ≃ Nonzero
    image-iff b o = X.With.stable-iff two-cosets o (from-image b o)

    fifteen-iff : Fifteen → T.∥ StableStem ∥₁ ≃ Nonzero
    fifteen-iff i = X.With.stable-iff two-cosets (B.witness i) (from-three i)

    five : GroupEquiv (Low.group 5) (Stable.group 5)
    five = Spectra.to-spectrum 5 Y.five

    odd-torsion : Nonzero → (r : ℕ) →
      GroupEquiv (Low.group (suc (2 · r))) (Stable.group (suc (2 · r)))
    odd-torsion n r = Spectra.to-spectrum _ (Y.odd (two-cosets n) r)

    embedding-from-three : Fifteen → isInjective E
    embedding-from-three = Quotient.injective q chart fourth-stem h s

  module AtTwo (u : Exponent) where
    private
      module A = Primary.On (TripledQuotient.bound first-onto h s a covers) times-48 u
      module Z = A.From x divides-at-nine
    open A public using (period)
    open Quotient.On x divides-at-nine u public using (divides; embedding)
    abstract
      two-primary : GroupEquiv (ℤGroup/ 16) (Stable.group 16)
      two-primary = Spectra.two Z.equivalence

      at-one : fst (fst (fst two-primary) (1 , tt)) ≡ pos 225 ℤ[ K ]· σ
      at-one = Spectra.at-one h Z.equivalence Z.at-one

      quotient : Nonzero → GroupEquiv (ℤGroup/ 16) C.Q
      quotient n = Quotient.On.equivalence x divides-at-nine u (quotient-16 n)

      quotient-at-one : (n : Nonzero) → fst (fst (quotient n)) (1 , tt) ≡ fst C.project x
      quotient-at-one n = Quotient.On.at-one x divides-at-nine u (quotient-16 n)
